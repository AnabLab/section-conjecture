import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.IsSMulRegular

/-! # Tensor injectivity over a discrete valuation ring -/

namespace SectionConjecture.RelPic

open IsLocalRing
open scoped TensorProduct Pointwise

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Flat R N]

/-- Over a DVR, an injection into a flat module with injective special fibre
remains injective after tensoring with any module. -/
theorem rTensor_injective_of_dvr_of_injective (d : M →ₗ[R] N)
    (hd : Function.Injective d)
    (hsp : Function.Injective (d.rTensor (ResidueField R)))
    (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Injective (d.rTensor A) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπκ : π • (1 : ResidueField R) = 0 := by
    rw [Algebra.smul_def, mul_one, ResidueField.algebraMap_eq, residue_eq_zero_iff,
      hπ.maximalIdeal_eq]
    exact Ideal.subset_span (by simp)
  have hreg : IsSMulRegular (N ⧸ d.range) π := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem d.range π).mpr
    intro y hy
    obtain ⟨x, hx⟩ := hy
    have hdx : d.rTensor (ResidueField R) (x ⊗ₜ[R] (1 : ResidueField R)) = 0 := by
      rw [LinearMap.rTensor_tmul, hx, TensorProduct.smul_tmul, hπκ, TensorProduct.tmul_zero]
    have hxzero : x ⊗ₜ[R] (1 : ResidueField R) = 0 :=
      (injective_iff_map_eq_zero _).mp hsp _ hdx
    have hxmem : x ∈ maximalIdeal R • (⊤ : Submodule R M) := by
      let e := TensorProduct.tensorQuotEquivQuotSMul M (maximalIdeal R)
      rw [← Submodule.Quotient.mk_eq_zero]
      apply e.symm.injective
      exact (TensorProduct.tensorQuotEquivQuotSMul_symm_mk (maximalIdeal R) x).trans
        (hxzero.trans (map_zero e.symm).symm)
    rw [hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul] at hxmem
    obtain ⟨x₀, _, hx₀⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxmem
    refine ⟨x₀, (smul_right_injective N hπ.ne_zero) ?_⟩
    change π • d x₀ = π • y
    rw [← map_smul, hx₀, hx]
  have : Module.IsTorsionFree R (N ⧸ d.range) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r q hq
    by_cases hr : r = 0
    · exact Or.inl hr
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
      exact Or.inr (((u.isSMulRegular _).mul (hreg.pow n)).right_eq_zero_of_smul hq)
  exact (d.lTensor_inj_iff_rTensor_inj A).mp
    (LinearMap.lTensor_injective_of_exact_of_flat d.range.mkQ d.range.mkQ_surjective
      d hd d.exact_map_mkQ_range A)

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Module.Flat R M]

/-- A map of flat modules over a DVR is universally injective if it is injective
on the generic and special fibres. -/
theorem rTensor_injective_of_dvr (d : M →ₗ[R] N)
    (hgen : Function.Injective (d.rTensor K))
    (hsp : Function.Injective (d.rTensor (ResidueField R)))
    (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Injective (d.rTensor A) := by
  have ht : Function.Injective (fun x : M => x ⊗ₜ[R] (1 : K)) := by
    have hi := (Module.Flat.lTensor_preserves_injective_linearMap (M := M)
      (Algebra.linearMap R K) (IsFractionRing.injective R K)).comp
      (TensorProduct.rid R M).symm.injective
    intro x y hxy
    apply hi
    simpa only [Function.comp_apply, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
      Algebra.linearMap_apply, map_one] using hxy
  apply rTensor_injective_of_dvr_of_injective d _ hsp A
  intro x y heq
  apply ht
  apply hgen
  simp only [LinearMap.rTensor_tmul, heq]

end SectionConjecture.RelPic
