/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.FieldTheory.AbsoluteGaloisGroupMap
import SectionConjecture.Ported.TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension

/-!
# The cyclotomic character along a map of absolute Galois groups

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Cyclotomic/Map.lean`.
Uses the earlier decomposition map and keeps just the formula for a chosen embedding.
-/

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L]

/-- **The cyclotomic character along a map of absolute Galois groups.** For a `K`-embedding
`τ : Kˢ →ₐ[K] Lˢ` of separable closures, the cyclotomic character of `g ∈ Gal(Lˢ/L)` is that of
its image `absoluteGaloisGroupMap τ g` in `Gal(Kˢ/K)`. -/
theorem cyclotomicCharacter_absoluteGaloisGroupMap [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (g : AbsoluteGaloisGroup L) :
    cyclotomicCharacter (SeparableClosure K) p (absoluteGaloisGroupMap τ g).toRingEquiv =
      cyclotomicCharacter (SeparableClosure L) p g.toRingEquiv :=
  (cyclotomicCharacter_eq_of_injective p (f := τ.toRingHom) τ.injective
    (fun x ↦ (absoluteGaloisGroupMap_commutes τ g x).symm)
    fun H i ↦ let ⟨_, hζ⟩ := H i; hζ.exists_isPrimitiveRoot_of_isSepClosed K).symm

end TauCeti
