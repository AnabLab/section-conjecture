/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/

import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Character
import TauCeti.Algebra.Module.CharacterModule
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Tate.Inflation
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Associativity
import SectionConjecture.Ported.TauCeti.TateCohomology.Cup.Character
import SectionConjecture.Ported.TauCeti.TateCohomology.Cup.GradedComm

/-!
# Character formula and refinement of the Artin map

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Formation/ArtinMap.lean`.
This excerpt gives the character formula, uniqueness and compatibility with quotient maps.
The pinned identification in Tate degree `-2` is the generic one. In the source revision,
`NormalLayer.tateHMinusTwoEquivAbelianization` composes that identification with negation.
The local definition `arithmeticArtinMap` below accounts for this sign, and its basic
properties follow from the pinned finite Artin map. This keeps the arithmetic Frobenius
convention in the character formula.
-/

noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F) (L : NormalLayer G)

/-- The finite Artin map with the arithmetic Frobenius convention of the character formula.

At the pin `3bed7e37`, `NormalLayer.tateHMinusTwoEquivAbelianization` is
`TateCohomology.HNegTwoAddEquivAbelianization`. At `e4721ea7` the same definition
composes that equivalence with `AddEquiv.neg`. Thus the newer `ClassFormation.artinMap`
is the negative of the pinned `ClassFormation.artinMap`. -/
def arithmeticArtinMap : F.level L.ground →+ Additive (Abelianization L.Gal) :=
  -cf.artinMap L

theorem arithmeticArtinMap_apply (a : F.level L.ground) :
    cf.arithmeticArtinMap L a = -cf.artinMap L a := rfl

theorem arithmeticArtinMap_eq_zero_iff (a : F.level L.ground) :
    cf.arithmeticArtinMap L a = 0 ↔ a ∈ L.normSubgroup F := by
  rw [arithmeticArtinMap_apply, neg_eq_zero, artinMap_eq_zero_iff]

theorem surjective_arithmeticArtinMap : Function.Surjective (cf.arithmeticArtinMap L) := by
  intro σ
  obtain ⟨a, ha⟩ := cf.surjective_artinMap L (-σ)
  exact ⟨a, by rw [arithmeticArtinMap_apply, ha, neg_neg]⟩

theorem arithmeticArtinMap_groundNorm {small big : NormalLayer G} (T : LayerRestriction small big)
    (b : F.level small.ground) :
    cf.arithmeticArtinMap big (T.groundNorm F b) =
      T.inclusionHom (cf.arithmeticArtinMap small b) := by
  rw [arithmeticArtinMap_apply, arithmeticArtinMap_apply, map_neg, artinMap_groundNorm]

/-! ### The character formula -/

private theorem inv_cupFundamentalClass_zero (x : L.TrivialTateH 0) :
    cf.inv L ((L.tateHIsoH F 2).hom (cf.cupFundamentalClass L 0 x)) =
      ZMod.toRatAddCircle (Nat.card L.Gal)
        (TateCohomology.H0LinearEquivTrivialIntZModCard L.Gal x) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective
    (TateCohomology.H0LinearEquivTrivialIntZModCard L.Gal x)
  have hx : x = k • TateCohomology.trivialTateHZeroOne L.Gal := by
    apply (TateCohomology.H0LinearEquivTrivialIntZModCard L.Gal).injective
    rw [map_zsmul, TateCohomology.H0LinearEquivTrivialIntZModCard_trivialTateHZeroOne,
      zsmul_one, hk]
  rw [hx, map_zsmul, map_zsmul, cupFundamentalClass_apply,
    cupClass_trivialTateHZeroOne, map_zsmul, Iso.inv_hom_id_apply,
    map_zsmul, inv_fundamentalClass, map_zsmul,
    TateCohomology.H0LinearEquivTrivialIntZModCard_trivialTateHZeroOne]
  congr 1
  rw [← L.degree_eq_natCard_gal]
  simpa only [Nat.cast_one] using (ZMod.toRatAddCircle_natCast L.degree 1).symm

/-- **The character formula for the Artin map**: for every character `χ` of the abelianized Galois
group, `χ (arithmeticArtinMap a) = inv (a₀ ∪ δχ)`, where `a₀` is the zero-dimensional Tate class of `a` and
`δχ` is the connecting class of `χ`. -/
@[simp]
theorem character_arithmeticArtinMap (a : F.level L.ground)
    (chi : Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ)) :
    cf.inv L (L.artinCharacterCup F a chi) = chi (cf.arithmeticArtinMap L a) := by
  let sigma := L.tateHMinusTwoEquivAbelianization.symm (cf.artinMap L a)
  let pairing :=
    (tateCohomologyFunctor 0).map (λ_ (Rep.trivial ℤ L.Gal ℤ)).hom
      (TateCohomology.cup (Rep.trivial ℤ L.Gal ℤ) (Rep.trivial ℤ L.Gal ℤ)
        (-2) 2 0 (by omega) sigma (L.characterConnectingClass chi))
  have hcup :
      L.artinCharacterCup F a chi =
        (L.tateHIsoH F 2).hom (cf.cupFundamentalClass L 0 pairing) := by
    rw [NormalLayer.artinCharacterCup_apply,
      ← cf.cupFundamentalClass_artinMap L a, cupFundamentalClass_apply, cupClass_apply]
    congr 1
    rw [cupFundamentalClass_apply, cupClass_apply]
    dsimp only [pairing, sigma]
    have hstruct :
        ((λ_ (L.rep F)).hom ▷ Rep.trivial ℤ L.Gal ℤ) ≫ (ρ_ (L.rep F)).hom =
          (α_ (𝟙_ (Rep ℤ L.Gal)) (L.rep F) (Rep.trivial ℤ L.Gal ℤ)).hom ≫
            ((𝟙_ (Rep ℤ L.Gal)) ◁ (β_ (L.rep F) (Rep.trivial ℤ L.Gal ℤ)).hom) ≫
            (α_ (𝟙_ (Rep ℤ L.Gal)) (Rep.trivial ℤ L.Gal ℤ) (L.rep F)).inv ≫
            ((λ_ (Rep.trivial ℤ L.Gal ℤ)).hom ▷ L.rep F) ≫ (λ_ (L.rep F)).hom := by
      -- `Rep.trivial ℤ L.Gal ℤ` is the tensor unit, but the braided coherence tactic needs
      -- that unit displayed as `𝟙_ (Rep ℤ L.Gal)` in order to recognize the unit braiding.
      change ((λ_ (L.rep F)).hom ▷ (𝟙_ (Rep ℤ L.Gal))) ≫ (ρ_ (L.rep F)).hom =
        (α_ (𝟙_ (Rep ℤ L.Gal)) (L.rep F) (𝟙_ (Rep ℤ L.Gal))).hom ≫
          ((𝟙_ (Rep ℤ L.Gal)) ◁ (β_ (L.rep F) (𝟙_ (Rep ℤ L.Gal))).hom) ≫
          (α_ (𝟙_ (Rep ℤ L.Gal)) (𝟙_ (Rep ℤ L.Gal)) (L.rep F)).inv ≫
          ((λ_ (𝟙_ (Rep ℤ L.Gal))).hom ▷ L.rep F) ≫ (λ_ (L.rep F)).hom
      rw [braiding_tensorUnit_right]
      monoidal
    simp only [Int.reduceAdd]
    rw [TateCohomology.cup_map_left, ← ModuleCat.comp_apply, ← Functor.map_comp, hstruct,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply]
    -- Reassociate so that graded commutativity can exchange the degree-two factors.
    have hAssoc₁ := TateCohomology.cup_assoc
      (𝟙_ (Rep ℤ L.Gal)) (L.rep F) (Rep.trivial ℤ L.Gal ℤ)
      (p := -2) (q := 2) (s := 2) (r₁ := 0) (r₂ := 4) (r := 2)
      (by omega) (by omega) (by omega) sigma
      ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)) (L.characterConnectingClass chi)
    have hAssoc₁' :
        (tateCohomologyFunctor 2).map
            (α_ (𝟙_ (Rep ℤ L.Gal)) (L.rep F) (Rep.trivial ℤ L.Gal ℤ)).hom
          (TateCohomology.cup ((𝟙_ (Rep ℤ L.Gal)) ⊗ L.rep F)
            (Rep.trivial ℤ L.Gal ℤ) 0 2 2 (by omega)
            (TateCohomology.cup (Rep.trivial ℤ L.Gal ℤ) (L.rep F) (-2) 2 0 (by omega)
              sigma ((L.tateHIsoH F 2).inv (cf.fundamentalClass L)))
            (L.characterConnectingClass chi)) =
          TateCohomology.cup (𝟙_ (Rep ℤ L.Gal))
            ((L.rep F) ⊗ Rep.trivial ℤ L.Gal ℤ) (-2) 4 2 (by omega) sigma
            (TateCohomology.cup (L.rep F) (Rep.trivial ℤ L.Gal ℤ) 2 2 4 (by omega)
              ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))
              (L.characterConnectingClass chi)) := by
      exact hAssoc₁
    rw [hAssoc₁', ← TateCohomology.cup_map_right, TateCohomology.cup_gradedComm]
    rw [Int.negOnePow_even (2 * 2) ⟨2, rfl⟩, one_smul]
    -- Reassociate back; the intervening associator and its inverse then cancel.
    have hAssoc₂ := TateCohomology.cup_assoc
      (𝟙_ (Rep ℤ L.Gal)) (Rep.trivial ℤ L.Gal ℤ) (L.rep F)
      (p := -2) (q := 2) (s := 2) (r₁ := 0) (r₂ := 4) (r := 2)
      (by omega) (by omega) (by omega) sigma (L.characterConnectingClass chi)
      ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))
    have hAssoc₂' :
        (tateCohomologyFunctor 2).map
            (α_ (𝟙_ (Rep ℤ L.Gal)) (Rep.trivial ℤ L.Gal ℤ) (L.rep F)).hom
          (TateCohomology.cup ((𝟙_ (Rep ℤ L.Gal)) ⊗ Rep.trivial ℤ L.Gal ℤ)
            (L.rep F) 0 2 2 (by omega)
            (TateCohomology.cup (Rep.trivial ℤ L.Gal ℤ) (Rep.trivial ℤ L.Gal ℤ)
              (-2) 2 0 (by omega) sigma (L.characterConnectingClass chi))
            ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))) =
          TateCohomology.cup (𝟙_ (Rep ℤ L.Gal))
            (Rep.trivial ℤ L.Gal ℤ ⊗ L.rep F) (-2) 4 2 (by omega) sigma
            (TateCohomology.cup (Rep.trivial ℤ L.Gal ℤ) (L.rep F) 2 2 4 (by omega)
              (L.characterConnectingClass chi)
              ((L.tateHIsoH F 2).inv (cf.fundamentalClass L))) := by
      exact hAssoc₂
    have hcancel (z : tateCohomology
        (((𝟙_ (Rep ℤ L.Gal)) ⊗ Rep.trivial ℤ L.Gal ℤ) ⊗ L.rep F) 2) :
        (tateCohomologyFunctor 2).map
            (α_ (𝟙_ (Rep ℤ L.Gal)) (Rep.trivial ℤ L.Gal ℤ) (L.rep F)).inv
          ((tateCohomologyFunctor 2).map
            (α_ (𝟙_ (Rep ℤ L.Gal)) (Rep.trivial ℤ L.Gal ℤ) (L.rep F)).hom z) = z := by
      rw [← ModuleCat.comp_apply, ← Functor.map_comp, Iso.hom_inv_id,
        (tateCohomologyFunctor 2).map_id]
      rfl
    rw [← hAssoc₂', hcancel, ← TateCohomology.cup_map_left]
  rw [hcup, cf.inv_cupFundamentalClass_zero]
  -- The pinned layer uses the generic degree -2 identification, so the pairing
  -- gives the negative of the pinned symbol.
  have hsigma : sigma = TateCohomology.HNegTwoAddEquivAbelianization.symm
      (cf.artinMap L a) := by
    apply L.tateHMinusTwoEquivAbelianization.injective
    simp only [sigma, AddEquiv.apply_symm_apply,
      NormalLayer.tateHMinusTwoEquivAbelianization_apply]
  simp only [pairing, NormalLayer.characterConnectingClass_def, hsigma]
  rw [TateCohomology.toRatAddCircle_map_leftUnitor_cup_characterConnectingClass,
    arithmeticArtinMap_apply, map_neg]

/-- **Uniqueness of the Artin map**: a homomorphism `φ` from the ground level to the abelianized
Galois group which satisfies the character formula `χ (φ a) = inv (a₀ ∪ δχ)` for every `a` and
every character `χ` is the Artin map. -/
theorem eq_arithmeticArtinMap_of_character (φ : F.level L.ground →+ Additive (Abelianization L.Gal))
    (hφ : ∀ (a : F.level L.ground) (chi : Additive (Abelianization L.Gal) →+ AddCircle (1 : ℚ)),
      chi (φ a) = cf.inv L (L.artinCharacterCup F a chi)) :
    φ = cf.arithmeticArtinMap L := by
  refine AddMonoidHom.ext fun a ↦ sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply ?_)
  intro chi
  rw [map_sub, sub_eq_zero]
  exact (hφ a chi).trans (cf.character_arithmeticArtinMap L a chi)

/-! ### Refinement of the top field -/

/-- **Passage to a quotient extension corresponds to the quotient map on Galois groups**, the
fourth Artin–Tate functoriality diagram. Under a refinement of the top field from `K` to `L`, the
Artin symbol for `K/F` is the image of the Artin symbol for `L/F` under
`Gal(L/F)^ab → Gal(K/F)^ab`. -/
@[simp]
theorem arithmeticArtinMap_quotient {old new : NormalLayer G} (T : LayerRefinement old new)
    (a : F.level old.ground) :
    cf.arithmeticArtinMap old a = T.quotientHom (cf.arithmeticArtinMap new (T.groundEquiv F a)) := by
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro chi
  rw [map_sub, sub_eq_zero]
  calc
    chi (cf.arithmeticArtinMap old a) = cf.inv old (old.artinCharacterCup F a chi) :=
      (cf.character_arithmeticArtinMap old a chi).symm
    _ = cf.inv new
        (new.artinCharacterCup F (T.groundEquiv F a) (chi.comp T.quotientHom)) :=
      (cf.inv_artinCharacterCup_comp_quotientHom T a chi).symm
    _ = (chi.comp T.quotientHom) (cf.arithmeticArtinMap new (T.groundEquiv F a)) :=
      cf.character_arithmeticArtinMap new (T.groundEquiv F a) (chi.comp T.quotientHom)

end TauCeti.ClassFieldTheory.ClassFormation
