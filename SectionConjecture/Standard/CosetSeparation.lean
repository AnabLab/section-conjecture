import SectionConjecture.Standard.InvariantCoordinates

/-!
# Separation by integral coordinates on cosets

For the finite torsion quotient in draft §4, `splitlocal.tex` l.15–23, interpolate the
indicator of the identity coset using algebraic coefficients. Replacing the functions in
this expansion by integral coordinates preserves the indicator because it is constant
on cosets.
-/

namespace SectionConjecture.Standard

variable {F K G J : Type} [Field F] [NormedField K] [Algebra F K]

/-- Interpolate a point indicator at the finite level of draft §4, `splitlocal.tex`
l.15–23, by multiplying functions that each vanish at one other point. -/
private lemma single_mem_adjoin_of_separates [Finite G] [DecidableEq G] (B : Set (G → K))
    (halg : ∀ f ∈ B, ∀ x, IsAlgebraic F (f x))
    (hsep : ∀ x y : G, x ≠ y → ∃ f ∈ B, f x ≠ f y) (x : G) :
    Pi.single x (1 : K) ∈ Algebra.adjoin (Subalgebra.algebraicClosure F K) B := by
  let R := Subalgebra.algebraicClosure F K
  let A := Algebra.adjoin R B
  have step (z : {z : G // z ≠ x}) : ∃ u ∈ A, u x = 1 ∧ u z = 0 := by
    obtain ⟨f, hf, hne⟩ := hsep x z z.property.symm
    let a : R := ⟨f z, halg f hf z⟩
    let d : R := ⟨(f x - f z)⁻¹, ((halg f hf x).sub (halg f hf z)).inv⟩
    refine ⟨_, A.smul_mem (A.sub_mem (Algebra.subset_adjoin hf) (A.algebraMap_mem a)) d, ?_, ?_⟩
    · change (f x - f z)⁻¹ * (f x - f z) = 1
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
    · change (f x - f z)⁻¹ * (f z - f z) = 0
      rw [sub_self, mul_zero]
  let := Fintype.ofFinite {z : G // z ≠ x}
  choose u hu hx hz using step
  have hprod : ∏ z, u z = Pi.single x (1 : K) := by
    funext t
    rw [Finset.prod_apply]
    by_cases ht : t = x
    · simp [ht, hx]
    · rw [Pi.single_eq_of_ne ht]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨t, ht⟩) (hz ⟨t, ht⟩)
  rw [← hprod]
  exact A.prod_mem fun z _ ↦ hu z

/-- For draft §4, `splitlocal.tex` l.15–23, every subset indicator is a finite linear
combination with algebraic coefficients since `B` is already a multiplicative monoid. -/
private lemma indicator_mem_span_of_separates [Finite G] (B : Set (G → K))
    (halg : ∀ f ∈ B, ∀ x, IsAlgebraic F (f x))
    (hone : (1 : G → K) ∈ B)
    (hmul : ∀ f ∈ B, ∀ g ∈ B, f * g ∈ B)
    (hsep : ∀ x y : G, x ≠ y → ∃ f ∈ B, f x ≠ f y) (s : Set G) :
    s.indicator (1 : G → K) ∈ Submodule.span (Subalgebra.algebraicClosure F K) B := by
  classical
  let := Fintype.ofFinite G
  let M : Submonoid (G → K) := {
    carrier := B
    one_mem' := hone
    mul_mem' := fun hf hg ↦ hmul _ hf _ hg }
  let A := Algebra.adjoin (Subalgebra.algebraicClosure F K) (M : Set (G → K))
  suffices s.indicator (1 : G → K) ∈ A.toSubmodule by
    unfold A at this
    rwa [Algebra.adjoin_eq_span, M.closure_eq] at this
  rw [← Finset.univ_sum_single (s.indicator (1 : G → K))]
  refine A.sum_mem fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact single_mem_adjoin_of_separates B halg hsep x
  · simp [hx]

variable [AddCommGroup G] [IsUltrametricDist K]

/-- The integral coordinates constant on cosets detect the identity coset in the
finite torsion quotient for draft §4, `splitlocal.tex` l.15–23. -/
theorem mem_of_forall_integralCombination_eq [Finite G]
    (σ : J → K ≃ₐ[F] K) (ρ : J → G ≃+ G) (H : AddSubgroup G) (B : Set (G → K))
    (hH : ∀ t, ∀ y ∈ H, (ρ t).symm y ∈ H)
    (halg : ∀ f ∈ B, ∀ x, IsAlgebraic F (f x))
    (heq : ∀ f ∈ B, ∀ t x, f (ρ t x) = σ t (f x))
    (hone : (1 : G → K) ∈ B)
    (hmul : ∀ f ∈ B, ∀ g ∈ B, f * g ∈ B)
    (hsep : ∀ x y : G, x ≠ y → ∃ f ∈ B, f x ≠ f y)
    (y : G) (hy : ∀ f, IntegralCombination σ B f → CosetConstant H f → f y = f 0) : y ∈ H := by
  obtain ⟨n, a, b, hab⟩ := Submodule.mem_span_set'.mp
    (indicator_mem_span_of_separates B halg hone hmul hsep (H : Set G))
  have hsum (x : G) : ∑ i, (a i : K) * (b i : G → K) x = (H : Set G).indicator 1 x := by
    rw [← hab, Finset.sum_apply]
    rfl
  obtain ⟨c, hc, hcos, hpres⟩ := exists_coset_coordinates σ ρ H B hH heq
    (fun i ↦ (b i : G → K)) (fun i ↦ (b i).property)
  have hconst : CosetConstant H (fun x ↦ ∑ i, (a i : K) * (b i : G → K) x) := by
    classical
    intro x z hz
    simp [hsum, Set.indicator_apply, H.add_mem_cancel_right hz]
  have h := hpres (fun i ↦ (a i : K)) (fun i ↦ (a i).property) hconst
  have he : (H : Set G).indicator (1 : G → K) y = (H : Set G).indicator 1 0 := by
    rw [← hsum, ← hsum, h, h]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg ((a i : K) * ·) (hy _ (hc i) (hcos i))
  by_contra hny
  simp [hny, H.zero_mem] at he

end SectionConjecture.Standard
