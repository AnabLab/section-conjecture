import SectionConjecture.LogBound.Division.Presentation

/-!
# Finite coefficients for specializing a lifted tuple

Proposition 12.1 (`prop:two`). The graph and its marked sheets are
defined over a finite extension. The chart used to test smallness is
over the algebraic closure. We can transfer the evaluations of any
finite list to that chart by fixing coefficients of one presentation.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.SpecializedProjection

noncomputable section

variable {k : Type} [Field k] {σ : Type}

/-- A finite coefficient condition on a pair of ring maps. -/
def Fixed {U K : Type} [CommRing U] [CommRing K] [Algebra k K]
    (W : Finset k) (e ψ : U →+* K) : Prop :=
  ∀ w ∈ W, ∃ a : U, e a = algebraMap k K w ∧ ψ a = e a

private theorem polynomial (P : MvPolynomial σ k) :
    ∃ W : Finset k, ∀ {U K : Type} [CommRing U] [CommRing K] [Algebra k K]
      (e ψ : U →+* K), Fixed W e ψ → ∀ x : σ → U, ∃ a : U,
        e a = aeval (e ∘ x) P ∧ ψ a = aeval (ψ ∘ x) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C w =>
    refine ⟨{w}, ?_⟩
    intro U K _ _ _ e ψ h x
    obtain ⟨a, ha, hb⟩ := h w (Finset.mem_singleton_self w)
    exact ⟨a, by rw [aeval_C, ha], by rw [aeval_C, hb, ha]⟩
  | add P Q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨s ∪ t, ?_⟩
    intro U K _ _ _ e ψ h x
    obtain ⟨a, ha, hb⟩ := hs e ψ (fun w hw => h w (Finset.mem_union_left t hw)) x
    obtain ⟨b, hc, hd⟩ := ht e ψ (fun w hw => h w (Finset.mem_union_right s hw)) x
    exact ⟨a + b, by rw [map_add, map_add, ha, hc], by rw [map_add, map_add, hb, hd]⟩
  | mul_X P i hp =>
    obtain ⟨s, hs⟩ := hp
    refine ⟨s, ?_⟩
    intro U K _ _ _ e ψ h x
    obtain ⟨a, ha, hb⟩ := hs e ψ h x
    exact ⟨a * x i, by rw [map_mul, map_mul, ha, aeval_X]; rfl,
      by rw [map_mul, map_mul, hb, aeval_X]; rfl⟩

variable (k) {V : Type} [CommRing V] [Algebra k V] [Algebra.FiniteType k V]

/-- Enlarge a test list to generators and retain finitely many
coefficients. If the old values of the generators lie in the auxiliary
ring, every evaluation there fixing those coefficients extends to the
test list over the entire ground field. -/
theorem transfer (t : Finset V) :
    ∃ (s : Finset V) (W : Finset k), t ⊆ s ∧
      ∀ {U K : Type} [CommRing U] [CommRing K] [Algebra k K] (e ψ : U →+* K),
        Function.Injective e → Fixed W e ψ →
        ∀ g : V →ₐ[k] K, (∀ v ∈ s, ∃ a : U, e a = g v) →
          ∃ f : V →ₐ[k] K, ∀ v ∈ t, ∀ a : U, e a = g v → f v = ψ a := by
  classical
  obtain ⟨u, hu⟩ := Algebra.FiniteType.out (R := k) (A := V)
  let s := t ∪ u
  let z : s → V := Subtype.val
  have hs : Algebra.adjoin k (Set.range z) = ⊤ := by
    apply top_unique
    rw [← hu]
    exact Algebra.adjoin_mono (fun v hv => ⟨⟨v, Finset.mem_union_right t hv⟩, rfl⟩)
  obtain ⟨B⟩ := Division.Presentation.exists_for hs
  choose w hw using fun i => polynomial (B.poly i)
  have ht : t ⊆ s := fun _ h => Finset.mem_union_left u h
  refine ⟨s, Finset.univ.biUnion w, ht, ?_⟩
  intro U K _ _ _ e ψ he h g hg
  choose x hx using fun v : s => hg v v.2
  have hz : e ∘ x = g ∘ z := funext hx
  have hψ (i : Fin B.count) : aeval (ψ ∘ x) (B.poly i) = 0 := by
    obtain ⟨a, ha, hb⟩ := hw i e ψ (fun v hv =>
      h v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)) x
    rw [hz, B.vanish] at ha
    have h0 : a = 0 := he (ha.trans (map_zero e).symm)
    rw [← hb, h0, map_zero]
  obtain ⟨f, hf⟩ := B.realize (ψ ∘ x) hψ
  refine ⟨f, ?_⟩
  intro v hv a ha
  let i : s := ⟨v, ht hv⟩
  have hi : x i = a := he ((hx i).trans ha.symm)
  exact (congrFun hf i).trans (congrArg ψ hi)

end

end SectionConjecture.LogBound.SpecializedProjection
