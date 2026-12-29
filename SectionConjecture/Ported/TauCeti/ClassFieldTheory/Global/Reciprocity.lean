/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.ClassFormation
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.ArtinMap
import SectionConjecture.Ported.TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.FieldTheory.Galois.Abelian

/-!
# Finite global reciprocity and the norm index

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/Global/Reciprocity.lean`.
Uses earlier ports without the module system.
Includes the finite reciprocity isomorphism, the Artin map and its norm criterion, and the
norm index theorem for abelian extensions. To match the arithmetic convention, compose the
pinned `ClassFormation.artinEquiv` with negation, so that `globalArtinEquiv_mk` uses
`ClassFormation.arithmeticArtinMap`. The pinned abelianization is in `Abelianization`.
-/

noncomputable section

open NumberField

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

/-! ### Finite global reciprocity -/

/-- **Finite global reciprocity** `C_K / N_{L/K}(C_L) ≃ Gal(L/K)^ab` for a finite Galois extension
`L/K` of number fields, embedded in the separable closure of `K` by `ι`: the abstract Artin
reciprocity isomorphism in the arithmetic convention of the global class formation on the layer of
`L`, read through `globalLayerNormQuotientEquiv K L` and `layerGalEquiv ι`. -/
def globalArtinEquiv (ι : L →ₐ[K] SeparableClosure K) :
    Additive (IdeleClassGroup (𝓞 K) K ⧸ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) ≃+
      Additive (Abelianization Gal(L/K)) :=
  (globalLayerNormQuotientEquiv K L).trans <|
    ((globalClassFormation K).artinEquiv
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))).trans
      ((AddEquiv.neg _).trans (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr))

/-- **Finite global reciprocity is the abstract Artin map**: the image of the class of
`c ∈ C_K` is the Artin symbol, for the global class formation, of `c` regarded as an element of
the ground level of the layer of `L`, carried to `Gal(L/K)^ab` by restriction along `ι`. -/
@[simp]
theorem globalArtinEquiv_mk (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinEquiv K L ι (.ofMul (c : IdeleClassGroup (𝓞 K) K ⧸
        (GlobalNumberFields.ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range)) =
      MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr
        ((globalClassFormation K).arithmeticArtinMap
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
          (NormalLayer.groundEquivOfOpenNormal (globalFormation K) (fixingOpenNormalSubgroup K L)
            (globalGroundEquiv K (.ofMul c)))) := by
  rw [ClassFormation.arithmeticArtinMap_apply, ClassFormation.artinMap_apply, ← globalLayerNormQuotientEquiv_mk]
  rfl

/-! ### The global Artin map -/

/-- The **global Artin map** `C_K → Gal(L/K)^ab` of a finite Galois extension `L/K` of number
fields: the class modulo `N_{L/K}(C_L)` followed by finite global reciprocity
`globalArtinEquiv K L ι`. -/
def globalArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    Additive (IdeleClassGroup (𝓞 K) K) →+ Additive (Abelianization Gal(L/K)) :=
  (globalArtinEquiv K L ι).toAddMonoidHom.comp
    (MonoidHom.toAdditive (QuotientGroup.mk' (GlobalNumberFields.ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range))

/-- The global Artin map is finite global reciprocity applied to the class modulo norms. -/
theorem globalArtinMap_apply (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinMap K L ι (.ofMul c) =
      globalArtinEquiv K L ι (.ofMul (c : IdeleClassGroup (𝓞 K) K ⧸
        (GlobalNumberFields.ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range)) :=
  (rfl)

/-- **The kernel of the global Artin map is the idele-class norm group**: the Artin symbol of
`c ∈ C_K` is trivial exactly when `c` is the norm of an idele class of `L`. -/
@[simp]
theorem globalArtinMap_eq_zero_iff (ι : L →ₐ[K] SeparableClosure K)
    (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinMap K L ι (.ofMul c) = 0 ↔
      c ∈ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  rw [globalArtinMap_apply, EmbeddingLike.map_eq_zero_iff, ofMul_eq_zero, QuotientGroup.eq_one_iff]

end Galois

/-! ### The norm index of an abelian extension -/

open scoped IsMulCommutative in
/-- **The norm index theorem**: for a finite abelian extension `L/K` of number fields,
`[C_K : N_{L/K}(C_L)] = [L : K]`, since finite global reciprocity identifies the norm quotient with
`Gal(L/K)^ab`, which is `Gal(L/K)` itself. -/
theorem card_ideleClassNormQuotient [IsAbelianGalois K L] :
    Nat.card (IdeleClassGroup (𝓞 K) K ⧸ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) = Module.finrank K L := by
  rw [Nat.card_congr (MulEquiv.toAdditive.symm (globalArtinEquiv K L IsSepClosed.lift)).toEquiv,
    ← Nat.card_congr (Abelianization.equivOfComm (H := Gal(L/K))).toEquiv,
    IsGalois.card_aut_eq_finrank]

end TauCeti.ClassFieldTheory
