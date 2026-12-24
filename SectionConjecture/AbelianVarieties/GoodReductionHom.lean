import SectionConjecture.AbelianVarieties.GoodReductionUnique
import SectionConjecture.Foundations.AbVarBridge

/-!
# Homomorphisms extend to good models

Over a discrete valuation ring `O ⊆ k`, every homomorphism `f : A → B` of abelian varieties over
`k` extends uniquely to a homomorphism of group schemes between given good models of `A` and `B`
(the Néron property of abelian schemes, BLR *Néron Models* §1.2 Def. 1 and Prop. 8).
openai/math proves it (`neron_extension_of_abelian_hom`).

* `ofTCHom f`: `f` as a morphism of the schemes of `ofTC A` and `ofTC B`.
* `GoodModel.IsExtension 𝒜 ℬ f F`: `F : 𝒜 → ℬ` respects the group laws and has generic fibre `f`.
* `GoodModel.existsUnique_isExtension`: such an `F` exists and is unique.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianScheme.HomExtension

namespace SectionConjecture

variable {k : Type} [Field k] {O : ValuationSubring k} {A B : AbelianVariety k}

/-- A homomorphism `f : A → B`, as a morphism between the schemes of `ofTC A` and `ofTC B`. -/
abbrev ofTCHom (f : A ⟶ B) : (ofTC A).sch ⟶ (ofTC B).sch :=
  AbelianVariety.Hom.toOverHom f

instance (f : A ⟶ B) : IsMonHom (ofTCHom f) :=
  inferInstanceAs (IsMonHom (AbelianVariety.Hom.toOverHom f))

/-- **`F : 𝒜 → ℬ` extends `f : A → B`**: `F` is a homomorphism of group schemes over `O` whose
generic fibre is `f`, through the identifications of the generic fibres of `𝒜` and `ℬ` with `A`
and `B`. -/
def _root_.SAV.AbVar.GoodModel.IsExtension (𝒜 : (ofTC A).GoodModel O)
    (ℬ : (ofTC B).GoodModel O) (f : A ⟶ B) (F : 𝒜.sch ⟶ ℬ.sch) : Prop :=
  IsMonHom F ∧ (genericFibre O).map F ≫ ℬ.generic.hom = 𝒜.generic.hom ≫ ofTCHom f

/-- **Homomorphisms extend uniquely to good models** over a discrete valuation ring (the Néron
property of abelian schemes). -/
theorem _root_.SAV.AbVar.GoodModel.existsUnique_isExtension [IsDiscreteValuationRing O]
    (𝒜 : (ofTC A).GoodModel O) (ℬ : (ofTC B).GoodModel O) (f : A ⟶ B) :
    ∃! F : 𝒜.sch ⟶ ℬ.sch, 𝒜.IsExtension ℬ f F := by
  have hiff (F : 𝒜.sch ⟶ ℬ.sch) :
      (genericFibre O).map F = (𝒜.generic.hom ≫ ofTCHom f) ≫ ℬ.generic.inv ↔
        (genericFibre O).map F ≫ ℬ.generic.hom = 𝒜.generic.hom ≫ ofTCHom f :=
    Iso.eq_comp_inv _
  obtain ⟨F, ⟨hF, hFφ⟩, huniq⟩ := neron_extension_of_abelian_hom (R := O) (K := k) 𝒜.sch ℬ.sch
    ((𝒜.generic.hom ≫ ofTCHom f) ≫ ℬ.generic.inv) inferInstance
  exact ⟨F, ⟨hF, (hiff F).mp hFφ⟩, fun G ⟨hG, hGf⟩ => huniq G ⟨hG, (hiff G).mpr hGf⟩⟩

end SectionConjecture
