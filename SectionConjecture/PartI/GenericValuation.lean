import SectionConjecture.PartI.MetroResidueDisk

/-!
# The valuation of the generic point of the special fibre of a good model (D3)

Step D3 of Lemma 4.1 (#869) takes the good model of the curve as its input (decision on #869,
issuecomment-8028466433). Let `X` be a smooth projective curve over `ℂ_p` with function field
`F`, given by a flat monomorphism `η : Spec F → X`, and `𝒳` a good model of `X` over `𝒪_{ℂ_p}`
(`SmoothProjCurve.GoodModel`). The special fibre `𝒳_s` is smooth and connected, hence
irreducible, with generic point `ξ`. Its local ring `𝒪_{𝒳,ξ}` is a valuation ring of `F`: on an
affine chart it is the Gauss valuation. This valuation is the `O_Y` of D3.

`GoodModel.IsSpecialFibreValuation 𝒳 η O_Y` says that `O_Y` is this valuation, in the form that
the proof of D3.8 (`exists_residueDisks_kummer`) uses. There is a morphism `φ : Spec O_Y → 𝒳`
with three properties:
* it extends the generic point `Spec F → 𝒳`;
* it maps the closed point of `Spec O_Y` to the generic point `ξ` of `𝒳_s`, the point that
  specializes to every point of `𝒳_s`;
* its map of stalks `𝒪_{𝒳,ξ} → O_Y` is an isomorphism.

The valuative criterion for the proper `𝒳` gives `φ` for every `O_Y` over `𝒪_{ℂ_p}`. The content
lies in the second and third properties.

Supplying such an `O_Y` from the model, together with `hF0` and `hgenus`, is #1031.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture

namespace SmoothProjCurve.GoodModel

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F] {X : SmoothProjCurve ℂ_[p]}

/-- The generic point `Spec F → 𝒳` of a good model `𝒳` of `X` over `𝒪_{ℂ_p}`: the point
`η : Spec F → X`, followed by the identification of `X` with the generic fibre of `𝒳` and the
projection of the generic fibre to `𝒳`. -/
def genericPoint (𝒳 : X.GoodModel (PadicComplexInt p)) (η : SAV.spec ℂ_[p] F ⟶ X.toOver) :
    Spec (.of F) ⟶ 𝒳.sch.left :=
  η.left ≫ 𝒳.generic.inv.left ≫ pullback.fst _ _

/-- **`O_Y` is the valuation of the generic point of the special fibre of `𝒳`.** There is a
morphism `φ : Spec O_Y → 𝒳` with three properties:
* it extends the generic point `Spec F → 𝒳` (`genericPoint`);
* it maps the closed point of `Spec O_Y` to a point `ξ` that specializes to every point of the
  special fibre, which is the generic point of `𝒳_s`;
* its map of stalks `𝒪_{𝒳,ξ} → O_Y` is an isomorphism.

So `O_Y` is the image of `𝒪_{𝒳,ξ}` in `F`. -/
def IsSpecialFibreValuation (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (OY : OverInt p F) : Prop :=
  ∃ φ : Spec (.of OY.1) ⟶ 𝒳.sch.left,
    Spec.map (CommRingCat.ofHom (algebraMap OY.1 F)) ≫ φ = 𝒳.genericPoint η ∧
    (∀ x : 𝒳.sch.left, 𝒳.sch.hom.base x = IsLocalRing.closedPoint (PadicComplexInt p) →
      φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) ∧
    IsIso (φ.stalkMap (IsLocalRing.closedPoint OY.1))

end SmoothProjCurve.GoodModel

end SectionConjecture
