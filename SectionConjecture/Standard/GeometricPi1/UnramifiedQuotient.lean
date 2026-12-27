import SectionConjecture.PartI.FreeCover
import SectionConjecture.Standard.GeometricPi1.ConstantField

/-!
# Quotients of unramified quotients

If `Q'` is the group of an unramified Galois extension of a curve function field, then so is every
quotient of `Q'` (`IsUnramifiedQuotient.of_surjective`).
-/

noncomputable section

open scoped Pointwise

namespace SectionConjecture.Standard.GeometricPi1

/-- A quotient of an unramified quotient is an unramified quotient: take the fixed field. A
stabilizer element of a place of the fixed field lifts to a stabilizer element of a place of the
algebraic closure, which acts trivially on the large field. -/
theorem IsUnramifiedQuotient.of_surjective {k L Q' Q : Type} [Field k] [CharZero k] [Field L]
    [Algebra k L] [Group Q'] [Group Q] (h : IsUnramifiedQuotient k L Q') (f : Q' →* Q)
    (hf : Function.Surjective f) : IsUnramifiedQuotient k L Q := by
  obtain ⟨N', _, _, _, _, ⟨e⟩, hN'⟩ := h
  let T := AlgebraicClosure N'
  have : IsAlgClosure L T := IsAlgClosure.ofAlgebraic L N' T
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let := Algebra.compHom T (algebraMap k L)
  have : IsScalarTower k L T := .of_algebraMap_eq fun _ ↦ rfl
  let φ : Gal(N'/L) →* Q := f.comp e
  have hφ : Function.Surjective φ := hf.comp e.surjective
  let j : N' →ₐ[L] T := IsScalarTower.toAlgHom L N' T
  let N₀ := IntermediateField.fixedField φ.ker
  let N : IntermediateField L T := N₀.map j
  let i : N₀ ≃ₐ[L] N := N₀.equivMap j
  have : FiniteDimensional L N := i.toLinearEquiv.finiteDimensional
  have : IsGalois L N₀ := inferInstance
  have : IsGalois L N := IsGalois.of_algEquiv i
  have e' : Gal(N/L) ≃* Q := i.symm.autCongr.trans
    ((IsGalois.normalAutEquivQuotient φ.ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ))
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, ⟨e'⟩, fun V hV hVk ↦
    eq_one_of_valuation_stabilizer_of_closure (C := k) N (fun W hW hWk σ hσ x hx ↦ ?_)
      V hV hVk⟩
  obtain ⟨y, -, rfl⟩ := hx
  let ρ : Gal(N'/L) := AlgEquiv.restrictNormalHom N' σ
  have hρ (z : N') : algebraMap N' T (ρ z) = σ (algebraMap N' T z) :=
    AlgEquiv.restrictNormal_commutes σ N' z
  have h1 : ρ = 1 := by
    refine hN' (W.comap (algebraMap N' T)) (fun htop ↦ hW ?_) (fun c ↦ ?_) ρ ?_
    · let P : WeilCurves.FunctionField.Place N' T → False := fun P ↦ P.ne_top (top_unique
        fun x _ ↦ P.mem_of_isIntegral (Algebra.IsIntegral.isIntegral x))
      by_contra hne
      exact P ⟨W, hne, fun c ↦ (htop ▸ ValuationSubring.mem_top c : c ∈ W.comap (algebraMap N' T))⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hWk c
    · ext z
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        ValuationSubring.mem_comap, ValuationSubring.mem_comap,
        ← apply_mem_iff_of_smul_eq hσ (algebraMap N' T (ρ⁻¹ z)), ← hρ, ← AlgEquiv.mul_apply,
        mul_inv_cancel]
      rfl
  change σ (algebraMap N' T y) = algebraMap N' T y
  rw [← hρ, h1]
  rfl

end SectionConjecture.Standard.GeometricPi1
