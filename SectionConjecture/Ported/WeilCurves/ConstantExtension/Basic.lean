/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
Ported from https://github.com/lana-agents/weil-curves, commit 1cadab4e0a16f6a315a18e52369fbf45048ec503,
file `WeilCurves/ConstantExtension/Basic.lean`.
-/
import SectionConjecture.Ported.WeilCurves.FunctionField.Divisor

/-!
# Finite extensions of function fields

A finite extension of a function field over `k` is again a function field over `k`
(`WeilCurves.FunctionField.IsFunctionField.of_finite`).

This file contains only the first section of `WeilCurves/ConstantExtension/Basic.lean`; the
constant field extensions over finite fields of the original file are not needed here.
-/

namespace WeilCurves.FunctionField

open scoped IntermediateField

/-! ### Function fields are stable under finite extensions -/

section Transfer

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

/-- A finite extension of a function field over `k` is a function field over `k`. -/
theorem IsFunctionField.of_finite [IsFunctionField k K] [FiniteDimensional K L] :
    IsFunctionField k L := by
  obtain ⟨t, ht, hfin⟩ := IsFunctionField.exists_finite (k := k) (K := K)
  set φ : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  refine ⟨⟨φ t, ?_, ?_⟩⟩
  · exact (transcendental_algebraMap_iff (algebraMap K L).injective).mpr ht
  · set E := k⟮t⟯
    set E' := k⟮φ t⟯
    have hmap : E.map φ = E' := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
    let ψ : E ≃ₐ[k] E' := (IntermediateField.equivMap E φ).trans (IntermediateField.equivOfEq hmap)
    have h1 : (algebraMap E K).Finite := RingHom.finite_algebraMap.mpr hfin
    have h2 : (algebraMap K L).Finite := RingHom.finite_algebraMap.mpr inferInstance
    have h3 : ((algebraMap K L).comp (algebraMap E K)).Finite := h2.comp h1
    have h4 : (algebraMap E' L) =
        ((algebraMap K L).comp (algebraMap E K)).comp (ψ.symm : E' →+* E) := by
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply]
      have : ψ (ψ.symm x) = x := ψ.apply_symm_apply x
      conv_lhs => rw [← this]
      rfl
    have h5 : (algebraMap E' L).Finite := by
      rw [h4]
      exact h3.comp (RingHom.Finite.of_surjective _ ψ.symm.surjective)
    exact RingHom.finite_algebraMap.mp h5

end Transfer

end WeilCurves.FunctionField
