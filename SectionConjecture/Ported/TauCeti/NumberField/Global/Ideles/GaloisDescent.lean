/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.NumberField.Global.Adeles.GaloisDescent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension

/-!
# Galois descent for ideles

Ported from the TauCetiProject/TauCeti repository at
`e344229b94d169168c4cc1a09eaaf5f207ec1afc`, file
`TauCeti/NumberTheory/NumberField/Global/Ideles/GaloisDescent.lean`.
The result for idele class groups is omitted and imports are adjusted.

Extension of ideles is injective. In a Galois extension it identifies the ideles of
the base with the fixed ideles of the extension. Apply descent for adeles to an
idele and its inverse.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public section

noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The extension map of ideles is injective.** -/
theorem ideleExtension_injective : Function.Injective (ideleExtension K L) := fun a b h ↦
  Units.ext <| adeleExtension_injective K L <| by
    rw [← coe_ideleExtension, ← coe_ideleExtension, h]

/-- **Galois descent for ideles**: for a Galois extension `L/K`, an idele of `L` is extended from
an idele of `K` exactly when it is fixed by every element of `Gal(L/K)`. -/
theorem mem_range_ideleExtension_iff [IsGalois K L] {a : IdeleGroup (𝓞 L) L} :
    a ∈ (ideleExtension K L).range ↔
      ∀ σ : L ≃ₐ[K] L, adeleGaloisAction K L σ a = a := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨b, rfl⟩ σ
    rw [coe_ideleExtension]
    exact adeleGaloisAction_adeleExtension K L σ b
  -- The inverse of a fixed idele is fixed, so both the idele and its inverse descend.
  have ha' (σ : L ≃ₐ[K] L) :
      adeleGaloisAction K L σ (a⁻¹ : IdeleGroup (𝓞 L) L) = (a⁻¹ : IdeleGroup (𝓞 L) L) :=
    Units.eq_inv_of_mul_eq_one_left (by rw [← ha σ, ← map_mul, Units.mul_inv, map_one])
  obtain ⟨b, hb⟩ := (mem_range_adeleExtension_iff K L).2 ha
  obtain ⟨c, hc⟩ := (mem_range_adeleExtension_iff K L).2 ha'
  have hbc : b * c = 1 :=
    adeleExtension_injective K L (by rw [map_mul, hb, hc, Units.mul_inv, map_one])
  refine ⟨⟨b, c, hbc, mul_comm c b ▸ hbc⟩, Units.ext ?_⟩
  rw [coe_ideleExtension]
  exact hb

end TauCeti.GlobalNumberFields
