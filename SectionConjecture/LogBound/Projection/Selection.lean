import SectionConjecture.LogBound.Projection.Recovery

/-!
# Finite geometric choices of Proposition 11.1 (`prop:kummer2`)

First obtain the fixed choices for removing a single simple factor.
Iterate by strict decrease of Krull dimension. All quotients are taken
over the geometric base, before choosing any number field of definition.
-/

open SAV

namespace SectionConjecture.LogBound.Projection

open AV Kummer

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {G A : AbVar k}

/-- Finite family of proper quotients covering nongenerators. -/
def Step (G : AbVar k) (K : Type) [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (A : Fin n → AbVar k) (q : ∀ i, Map G (A i) K),
    (∀ i, (A i).dim < G.dim) ∧
    ∀ x : G.Point K, ¬Generates x → ∃ i, (q i).Recovers x

/-- One-step elimination from integral idempotents. -/
theorem step_of_cuts [IsAlgClosed k] [IsAlgClosed K] (h : HasCuts (ring G K)) :
    Step G K := by
  obtain ⟨n, f, N, hN, hc⟩ := h
  choose B π j hb hj hπ using fun i => cut_image (hN i).2.1 (hN i).2.2
  refine ⟨n, B, π, hb, fun x hx => ?_⟩
  unfold Generates at hx
  push Not at hx
  obtain ⟨φ, t, ht, he, hφ⟩ := hx
  obtain ⟨i, v, m, hm, hv⟩ := hc φ hφ
  exact ⟨i, recover_cut (hj i) (hN i).1 hm ht (hπ i) hv he⟩

def Map.comp {B : AbVar k} (q : Map A B K) (π : Map G A K) : Map G B K :=
  ⟨q.point.comp π.point, q.algebraic.comp π.algebraic, q.onto.comp π.onto⟩

theorem Map.Recovers.trans {B : AbVar k} {π : Map G A K} {q : Map A B K} {x : G.Point K}
    (h : π.Recovers x) (h' : q.Recovers (π.point x)) : (q.comp π).Recovers x := by
  obtain ⟨f, n, hf, hn, he⟩ := h
  obtain ⟨g, m, hg, hm, he'⟩ := h'
  refine ⟨f.comp g, m * n, hf.comp hg, Nat.mul_pos hm hn, ?_⟩
  change f (g (q.point (π.point x))) = _
  rw [he', map_nsmul, he, mul_smul]

/-- A fixed finite family with a generating choice for each point. -/
def Cover (G : AbVar k) (K : Type) [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (A : Fin n → AbVar k) (q : ∀ i, Map G (A i) K),
    ∀ x : G.Point K, ∃ i, (q i).Recovers x ∧ Generates ((q i).point x)

/-- Proposition 11.1 (`prop:kummer2`), composition of the finite
lists. Include the identity for generators of G. For each proper
quotient use its cover and `Map.Recovers.trans`. The index set can
be enumerated by `Fintype.equivFin` on an option of a finite sigma
type. The choices must precede x. -/
theorem cover_step (h : Step G K)
    (ih : ∀ B : AbVar k, B.dim < G.dim → Cover B K) : Cover G K := by
  classical
  obtain ⟨n, A, q, hA, hq⟩ := h
  choose r B p hp using fun i => ih (A i) (hA i)
  let I := Option (Σ i, Fin (r i))
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let C : I → AbVar k := fun o => o.elim G fun s => B s.1 s.2
  let π : ∀ o : I, Map G (C o) K := fun o => match o with
    | none => ⟨AddMonoidHom.id _, Represented.id, Function.surjective_id⟩
    | some s => (p s.1 s.2).comp (q s.1)
  suffices hs : ∀ x : G.Point K, ∃ o, (π o).Recovers x ∧ Generates ((π o).point x) by
    refine ⟨Fintype.card I, fun i => C (e i), fun i => π (e i), fun x => ?_⟩
    obtain ⟨o, ho⟩ := hs x
    obtain ⟨i, rfl⟩ := e.surjective o
    exact ⟨i, ho⟩
  intro x
  by_cases hx : Generates x
  · exact ⟨none, ⟨AddMonoidHom.id _, 1, Represented.id, one_pos, (one_nsmul x).symm⟩, hx⟩
  · obtain ⟨i, hi⟩ := hq x hx
    obtain ⟨l, hl, hg⟩ := hp i ((q i).point x)
    exact ⟨some ⟨i, l⟩, hi.trans hl, hg⟩

theorem cover_of_cuts [IsAlgClosed k] [IsAlgClosed K]
    (h : ∀ A : AbVar k, HasCuts (ring A K)) (G : AbVar k) : Cover G K := by
  induction G using (InvImage.wf (fun A : AbVar k => A.dim) wellFounded_lt).induction with
  | h G ih => exact cover_step (step_of_cuts (h G)) ih

end
end SectionConjecture.LogBound.Projection
