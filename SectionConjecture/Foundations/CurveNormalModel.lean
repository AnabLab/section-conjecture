import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.AlgebraicGeometry.NumericalDimension.NormalDivisors
import SectionConjecture.Foundations.FundamentalInequality

/-!
# Normal models of curves over a discrete valuation ring

The language of the split of S1 (#1977, `Standard.exists_goodModel_specialFibre_splitting`) by
normal models. Let `O ⊆ K` be a discrete valuation ring and `X` a smooth projective curve over `K`
with function field `F` (through a flat monomorphism `η : Spec F → X`).

* `SmoothProjCurve.NormalModel X O`: a normal model of `X` over `O`, an integral normal scheme,
  flat and projective over `O`, with generic fibre `X`.
* `NormalModel.fibre 𝒳 φ`: the fibre of `𝒳` along `φ : O → κ`, a scheme of finite type over `κ`.
* `NormalModel.IsComponentPoint 𝒳 ξ`: `ξ` is the generic point of an irreducible component of the
  special fibre.
* `NormalModel.IsComponentValuation 𝒳 η v ξ`: the valuation ring `v` of `F` is the local ring of
  `𝒳` at such a point `ξ`, in the form of `GoodModel.IsSpecialFibreValuation`.

A normal model is determined by these valuations (J. Rüth, *Models of curves and valuations*,
PhD thesis, Ulm, 2014, Chapter 3, Proposition 3.9). Over a henselian `O`, every finite nonempty set
of divisorial valuations arises from one (ibid., Proposition 3.16); over a general discrete
valuation ring this fails (ibid., Remark 3.17). `Standard/CurveNormalModels.lean` states the
pieces.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K]

/-- **A normal model** of the curve `X` over the valuation subring `O`: an integral normal scheme
`𝒳`, flat and projective over `Spec O`, with an isomorphism from its generic fibre to `X`.
Properness, which follows from projectivity, is recorded separately for the instances. -/
structure SmoothProjCurve.NormalModel (X : SmoothProjCurve K) (O : ValuationSubring K) where
  /-- The model over `Spec O`. -/
  sch : Over (Spec (.of O))
  [flat : Flat sch.hom]
  [projective : IsProjective sch.hom]
  [proper : IsProper sch.hom]
  [integral : IsIntegral sch.left]
  [normal : OAI.NumericalDimensionOne.StalkwiseNormal sch.left]
  /-- The generic fibre of `sch` is `X`. -/
  generic : (genericFibre O).obj sch ≅ X.toOver

attribute [instance] SmoothProjCurve.NormalModel.flat SmoothProjCurve.NormalModel.projective
  SmoothProjCurve.NormalModel.proper SmoothProjCurve.NormalModel.integral
  SmoothProjCurve.NormalModel.normal

namespace SmoothProjCurve.NormalModel

variable {X : SmoothProjCurve K} {O : ValuationSubring K} (𝒳 : X.NormalModel O)
  {F : Type} [Field F] [Algebra K F]

/-- `𝒳` as a separated scheme of finite type over `O`. -/
def toSFT : SFT (Spec (.of O)) where
  X := 𝒳.sch.left
  π := 𝒳.sch.hom
  sft := {}

/-- **The fibre** `𝒳 ×_O κ` of `𝒳` along `φ : O → κ`; the special fibre when `ker φ` is the
maximal ideal. -/
abbrev fibre {κ : Type} [Field κ] (φ : O →+* κ) : SFT (Spec (.of κ)) :=
  𝒳.toSFT.baseChange (Spec.map (CommRingCat.ofHom φ))

/-- The generic point `Spec F → 𝒳`: the point `η : Spec F → X`, followed by the identification of
`X` with the generic fibre and the projection of the generic fibre to `𝒳`. -/
def genericPoint (η : SAV.spec K F ⟶ X.toOver) : Spec (.of F) ⟶ 𝒳.sch.left :=
  η.left ≫ 𝒳.generic.inv.left ≫ pullback.fst _ _

/-- `ξ` is the generic point of an irreducible component of the special fibre: it lies over the
closed point of `Spec O`, and no other point of the special fibre specializes to it. -/
def IsComponentPoint (ξ : 𝒳.sch.left) : Prop :=
  𝒳.sch.hom.base ξ = closedPoint O ∧
    ∀ x : 𝒳.sch.left, 𝒳.sch.hom.base x = closedPoint O → x ⤳ ξ → x = ξ

/-- **`v` is the valuation of the component of the special fibre with generic point `ξ`.** `ξ` is
the generic point of a component (`IsComponentPoint`), and there is a morphism
`φ : Spec v → 𝒳` that extends the generic point `Spec F → 𝒳`, maps the closed point to `ξ`, and
induces an isomorphism `𝒪_{𝒳,ξ} → v` of stalks. -/
def IsComponentValuation (η : SAV.spec K F ⟶ X.toOver) (v : ValuationSubring F)
    (ξ : 𝒳.sch.left) : Prop :=
  𝒳.IsComponentPoint ξ ∧ ∃ φ : Spec (.of v) ⟶ 𝒳.sch.left,
    Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ φ = 𝒳.genericPoint η ∧
    φ.base (closedPoint v) = ξ ∧ IsIso (φ.stalkMap (closedPoint v))

end SmoothProjCurve.NormalModel

end SectionConjecture
