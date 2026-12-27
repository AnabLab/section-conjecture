/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.NumberTheory.ClassFieldTheory.Formation.Character
import SectionConjecture.Ported.TauCeti.TateCohomology.Cup.CharacterCarry
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Layer.FixedPoints

/-!
# Character classes and the cup product on a finite normal layer

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Character.lean`.
The pinned module supplies the connecting classes. This excerpt adds their cup products
and the formula for the carry on an open normal layer. It includes the composition lemma
from `TauCeti/RepresentationTheory/Homological/ContCohomology/CarryCocycle.lean` at the same revision.
-/

noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ContCohomology

variable {G : Type*} [Group G]

/-- The carry of a character composed with a homomorphism is the carry at the images. -/
@[simp]
theorem characterCarry_comp {H : Type*} [Group H] (χ : Additive G →+ AddCircle (1 : ℚ))
    (φ : H →* G) (h k : H) :
    characterCarry (χ.comp φ.toAdditive) h k = characterCarry χ (φ h) (φ k) := by
  simp [characterCarry]

end TauCeti.ContCohomology

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (L : NormalLayer G)

section Formation

variable (F : Formation G)

/-- The class `a₀ ∪ δχ ∈ H²(Γ, A^V)` used in the character formula for the Artin map, where `a₀`
is the degree-zero Tate class of `a` and `δχ` is the connecting class of the character `χ`.
The cup product lands in the cohomology of `A^V ⊗ ℤ`; the right unitor identifies this
coefficient representation with `A^V`, and positive Tate cohomology is then identified with
ordinary group cohomology. -/
def artinCharacterCup :
    F.level L.ground →+
      (Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ)) →+ L.H F 2 where
  toFun a :=
    { toFun := fun χ =>
        (L.tateHIsoH F 2).hom <|
          (tateCohomologyFunctor 2).map (ρ_ (L.rep F)).hom <|
            TateCohomology.cup (L.rep F) (Rep.trivial ℤ L.Gal ℤ) 0 2 2 (zero_add 2)
              (L.zeroTateClass F a) (L.characterConnectingClass χ)
      map_zero' := by simp
      map_add' := by intros; simp }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The Artin character cup evaluates as the Tate cup product of `a₀` with `δχ`, transported
through the right unitor and the comparison between positive Tate and ordinary cohomology. -/
theorem artinCharacterCup_apply (a : F.level L.ground)
    (χ : Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.artinCharacterCup F a χ =
      (L.tateHIsoH F 2).hom
        ((tateCohomologyFunctor 2).map (ρ_ (L.rep F)).hom
          (TateCohomology.cup (L.rep F) (Rep.trivial ℤ L.Gal ℤ) 0 2 2 (zero_add 2)
            (L.zeroTateClass F a) (L.characterConnectingClass χ))) :=
  by simp [artinCharacterCup]

/-- For the ground-level element attached to an invariant `x ∈ (A^V)^{U/V}`, the Artin character
cup `a₀ ∪ δχ` is the image of `δχ` under the map of coefficients `ℤ → A^V`, `n ↦ n • x`, written
as `n ↦ n ⊗ x ↦ x ⊗ n ↦ n • x`. -/
theorem artinCharacterCup_groundLevelEquiv (x : (L.rep F).ρ.invariants)
    (χ : Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.artinCharacterCup F (L.groundLevelEquiv F x) χ =
      (L.tateHIsoH F 2).hom ((tateCohomologyFunctor 2).map
        (Rep.tensorInvariant (Rep.trivial ℤ L.Gal ℤ) x ≫ (β_ _ (L.rep F)).hom ≫
          (ρ_ (L.rep F)).hom) (L.characterConnectingClass χ)) := by
  rw [artinCharacterCup_apply, zeroTateClass_groundLevelEquiv, TateCohomology.cup_zero_left,
    TateCohomology.cup0H_H0π]
  simp only [Functor.map_comp, ModuleCat.comp_apply]

/-- **The Artin character cup is the carry class.** For an invariant `x` of the coefficient
module of the layer and a character `χ` of its abelianized Galois group, the class `a₀ ∪ δχ` of
the character formula, for the ground-level element `a` corresponding to `x`, is the class of the
carry cocycle `(g, h) ↦ ⌊χ'(g) + χ'(h)⌋ • x`. -/
theorem artinCharacterCup_groundLevelEquiv_eq_H2π (x : (L.rep F).ρ.invariants)
    (χ : Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    L.artinCharacterCup F (L.groundLevelEquiv F x) χ =
      groupCohomology.H2π (L.rep F) (TauCeti.groupCohomology.characterCarryCocycles₂
        (χ.comp Abelianization.of.toAdditive) (L.rep F) x) := by
  rw [artinCharacterCup_apply, zeroTateClass_groundLevelEquiv, characterConnectingClass_def,
    TateCohomology.cup_characterConnectingClass_eq_H2π, ← Iso.app_inv, ← tateHIsoH_def]
  exact (L.tateHIsoH F 2).inv_hom_id_apply _

/-- The Artin character cup vanishes on the norm subgroup. -/
theorem artinCharacterCup_eq_zero_of_mem_normSubgroup (a : F.level L.ground)
    (χ : Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ))
    (ha : a ∈ L.normSubgroup F) :
    L.artinCharacterCup F a χ = 0 := by
  rw [← L.zeroTateClass_eq_zero_iff F a] at ha
  rw [artinCharacterCup_apply, ha]
  simp

end Formation

section OpenNormal

variable (V : OpenNormalSubgroup G)

/-- **The carry of a character of the layer `V ◁ G`, read on `G`.** If `ψ : G → ℚ/ℤ` reads a
character `χ` of the abelianized Galois group of the layer `V ◁ G` through the projection
`G → G ⧸ V`, then the carry of `χ` at the images of `g, h ∈ G` is the carry of `ψ` at `g, h`. -/
theorem characterCarry_galOfOpenNormalEquiv_symm
    (χ : Additive (Abelianization (ofOpenNormal V).Gal) →+ AddCircle (1 : ℚ))
    (ψ : Additive G →+ AddCircle (1 : ℚ))
    (hχψ : ∀ g : G, ψ (.ofMul g) =
      χ (.ofMul (Abelianization.of ((galOfOpenNormalEquiv V).symm (g : G ⧸ V.toSubgroup)))))
    (g h : G) :
    ContCohomology.characterCarry (χ.comp Abelianization.of.toAdditive)
        ((galOfOpenNormalEquiv V).symm (g : G ⧸ V.toSubgroup))
        ((galOfOpenNormalEquiv V).symm (h : G ⧸ V.toSubgroup)) =
      ContCohomology.characterCarry ψ g h := by
  have hψ' : ψ = (χ.comp Abelianization.of.toAdditive).comp (MonoidHom.toAdditive
      ((galOfOpenNormalEquiv V).symm.toMonoidHom.comp (QuotientGroup.mk' V.toSubgroup))) :=
    AddMonoidHom.ext fun g ↦ hχψ g.toMul
  simp only [hψ', ContCohomology.characterCarry_comp, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]

end OpenNormal

end TauCeti.ClassFieldTheory.NormalLayer
