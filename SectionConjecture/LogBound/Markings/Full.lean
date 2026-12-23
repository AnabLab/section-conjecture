import SectionConjecture.LogBound.Markings.Increase
import SectionConjecture.LogBound.Markings.Degree

/-!
# A full arithmetic marking at each centre of Proposition 12.1

The generic field L includes all fixed coefficients. An arbitrary
division over the completed algebraic closure can be used, in
particular the small one on the local branch.
-/

open SAV IntermediateField

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Marking

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {π : Projection G p}

private theorem descend {F K : Type} [Field F] [Field K] [Algebra F K]
    (A : AbVar F) {L T : IntermediateField F K} (hle : L ≤ T)
    {z : A.Point K} (hz : ∃ Q : A.Point L, A.map L.val Q = z) (M : ℕ) :
    ∃ P : A.Point T, A.map T.val P = M • z := by
  obtain ⟨Q, rfl⟩ := hz
  let e : L →ₐ[F] T := IntermediateField.inclusion hle
  have he : T.val.comp e = L.val := rfl
  exact ⟨M • A.map e Q, by rw [map_nsmul, ← AbVar.map_comp, he]⟩

/-- The projected multiple over the enlarged arithmetic graph. -/
theorem ModelAt.multiple {j : ℕ} (h : b.ModelAt π j)
    (E : IntermediateField π.F ℂ_[p]) (M : ℕ) :
    ∃ P : π.A.Point (E ⊔ b.arithmetic π j : IntermediateField π.F ℂ_[p]),
      π.A.map (E ⊔ b.arithmetic π j).val P = M • b.projected π j :=
  descend π.A le_sup_right h.descent M

/-- Mark one prescribed division of the projected multiple. The loss
of d bits is uniform in the centre, level and choice of division. -/
theorem Suitable.mark {j s : ℕ} (h : b.Suitable π j s)
    (E : IntermediateField π.F ℂ_[p]) [FiniteDimensional π.F E]
    {M d N l : ℕ} [NeZero N] (hM : 0 < M) (hd : Module.finrank π.F E * M ≤ 2 ^ d)
    (hN : N = 2 ^ l) (R : π.A.Point ℂ_[p]) (hR : N • R = M • b.projected π j) :
    ∃ D : Generic π.A (E ⊔ b.arithmetic π j) (2 * π.a) N,
      D.r = R ∧ ∀ z : Records (2 * π.a) N,
        (2 ^ (s + d) : ℕ) • z ∈ MulAction.orbit D.H (0 : Records (2 * π.a) N) := by
  obtain ⟨P, hP⟩ := h.multiple E M
  obtain ⟨D, hDP, hDr⟩ := Generic.exists_for π.dim P R (hR.trans hP.symm)
  refine ⟨D, hDr, D.translations hN ?_⟩
  rw [hDP, hP]
  exact h.translations.enlarge E hM hd

namespace Stages

variable {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)
  (E : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E]

/-- Ground field for the generic marking at index i. -/
def ground (i : ℕ) : IntermediateField f.π.F ℂ_[p] :=
  E ⊔ b.arithmetic f.π (r.round.index i)

/-- The full level and the orbit condition used in
`Marking.Component`, at each feasible position of the enlarged tower.
The same arithmetic graph also gives the base of the marked field. -/
theorem full_marking {M d : ℕ} (hM : 0 < M)
    (hd : Module.finrank f.π.F E * M ≤ 2 ^ d)
    (i : ℕ) (hi : (r.increase d).feasible i) (R : f.π.A.Point ℂ_[p])
    (hR : ((r.increase d).tower i hi).n • R =
      M • b.projected f.π (r.round.index i)) :
    let T := (r.increase d).tower i hi
    let _ : NeZero T.n := ⟨T.full.ne'⟩
    ∃ D : Generic f.π.A (r.ground E i) (2 * f.π.a) T.n,
      D.r = R ∧ (∀ z : Records (2 * f.π.a) T.n,
        T.M • z ∈ MulAction.orbit D.H (0 : Records (2 * f.π.a) T.n)) ∧
      ∃ C : D.Charts, Module.finrank (r.ground E i) C.marked = Nat.card D.H := by
  intro T inst
  have ht : T.n = 2 ^ (r.level i + r.level i) := by rw [pow_add]; rfl
  obtain ⟨D, hD, ho⟩ := (r.round.good i).1.mark E hM hd ht R hR
  obtain ⟨C⟩ := D.charts
  exact ⟨D, hD, ho, C, C.degree⟩

end Stages
end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
