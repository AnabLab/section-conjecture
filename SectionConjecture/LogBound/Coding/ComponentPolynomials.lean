import SectionConjecture.LogBound.Coding.TraceComponents

/-!
# Rational component polynomials of the cleared arc payload

Trperiod 917–920, pocode 121–162. Taking components does not add
any monomials, including time powers. The common norm estimate
uses all complex embeddings of the coefficient field.
-/

namespace SectionConjecture.LogBound.Coding.Components

noncomputable section

open NumberField MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {F : Type} [Field F] [NumberField F] {S : Type}
  (f : MvPolynomial S F) (i : Index F)

/-- Take the i-th rational component of each coefficient. -/
def component : MvPolynomial S ℚ :=
  ∑ m ∈ f.support, monomial m (part (AddMonoidAlgebra.coeff f m) i)

theorem coeff_component (m : S →₀ ℕ) :
    AddMonoidAlgebra.coeff (component f i) m = part (AddMonoidAlgebra.coeff f m) i := by
  classical
  rw [component, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    simp only [notMem_support_iff.mp h, part, map_zero, Finsupp.zero_apply]

theorem component_support : (component f i).support ⊆ f.support := by
  intro m hm
  by_contra h
  rw [mem_support_iff, coeff_component, notMem_support_iff.mp h, part, map_zero,
    Finsupp.zero_apply] at hm
  exact hm rfl

theorem component_degree : (component f i).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (component_support f i)

theorem component_clear {D : ℕ} (h : ∀ m, IsIntegral ℤ (D * f.coeff m)) :
    ∃ q : MvPolynomial S ℤ, map (algebraMap ℤ ℚ) q = C (D : ℚ) * component f i := by
  choose a ha using fun m => integral (h m) i
  refine ⟨∑ m ∈ f.support, monomial m (a m), ?_⟩
  rw [map_sum, component, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, ha]

theorem component_norm :
    ‖component f i‖ ≤ weight i * ∑ σ : F →ₐ[ℚ] ℂ, ‖map σ.toRingHom f‖ := by
  classical
  rw [norm_eq_sum_of_support_subset (component_support f i)]
  have h (σ : F →ₐ[ℚ] ℂ) : ‖map σ.toRingHom f‖ =
      ∑ m ∈ f.support, ‖σ (f.coeff m)‖ := by
    rw [norm_eq_sum_of_support_subset (support_map_subset ..)]
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  change ‖AddMonoidAlgebra.coeff (component f i) m‖ ≤ _
  rw [coeff_component]
  exact norm_part _ i

/-- Reassemble the original polynomial in every embedding, so the
identity is valid on all mixed jets in the point and time variables. -/
theorem reassemble {A : Type} [CommRing A] [Algebra ℚ A] (σ : F →ₐ[ℚ] A) :
    map σ.toRingHom f = ∑ j, C (σ (integralBasis F j)) *
      map (algebraMap ℚ A) (component f j) := by
  classical
  ext m
  rw [coeff_map, coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_component]
  have h := congrArg σ (recover (AddMonoidAlgebra.coeff f m))
  rw [map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Algebra.smul_def, map_mul, σ.commutes, mul_comm]

end
end SectionConjecture.LogBound.Coding.Components
