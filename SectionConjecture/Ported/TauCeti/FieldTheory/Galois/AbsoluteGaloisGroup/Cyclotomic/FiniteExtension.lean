/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import SectionConjecture.Ported.TauCeti.Euler.Shapiro
import SectionConjecture.Ported.TauCeti.Cyclotomic.CyclotomicCharacter
import SectionConjecture.Ported.TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The cyclotomic character along a finite extension

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Cyclotomic/FiniteExtension.lean`.
Keeps the formulas for restriction and extension. Uses the earlier extension map in Euler/Shapiro.
-/

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- **The cyclotomic character at the separable closure.** The cyclotomic character of
`g ∈ Gal(AlgebraicClosure K/K)` is that of its restriction to the separable closure. -/
@[simp]
theorem cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv (g : Field.absoluteGaloisGroup K) :
    cyclotomicCharacter (SeparableClosure K) p
        (absoluteGaloisGroupRestrictEquiv K g : AbsoluteGaloisGroup K).toRingEquiv =
      localCyclotomicCharacter p K g := by
  rw [localCyclotomicCharacter_apply]
  -- The algebra map of the intermediate field `SeparableClosure K` is its coercion
  -- (`IntermediateField.algebraMap_apply`), so restriction intertwines the two automorphisms.
  exact (cyclotomicCharacter_eq_of_injective p
    (algebraMap (SeparableClosure K) (AlgebraicClosure K)).injective
    (fun x ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply K g x).symm)
    fun H i ↦ let ⟨_, hζ⟩ := H i; hζ.exists_isPrimitiveRoot_of_isSepClosed K).symm

variable (L : Type*) [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)
  [FiniteDimensional K L]

/-- **The cyclotomic character along a finite extension.** For `L/K` finite embedded in `Kˢ` by
`σ`, the cyclotomic character of `τ ∈ G_L` is that of its image in `G_K`. -/
theorem localCyclotomicCharacter_absoluteGaloisGroupExtend (τ : Field.absoluteGaloisGroup L) :
    localCyclotomicCharacter p K (absoluteGaloisGroupExtend K L σ τ) =
      localCyclotomicCharacter p L τ := by
  rw [← cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv,
    ← cyclotomicCharacter_absoluteGaloisGroupRestrictEquiv]
  exact cyclotomicCharacter_eq_of_injective p
    (f := (separableClosureRingEquiv K L σ).toRingHom) (separableClosureRingEquiv K L σ).injective
    (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L σ τ)
    fun H i ↦ let ⟨ζ, hζ⟩ := H i
      ⟨_, hζ.map_of_injective (separableClosureRingEquiv K L σ).symm.injective⟩

end TauCeti
