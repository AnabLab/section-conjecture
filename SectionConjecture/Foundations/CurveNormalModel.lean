import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic

/-!
# Normal models of curves over a discrete valuation ring

The language of the split of S1 (#1977, `Standard.exists_goodModel_specialFibre_splitting`) by
normal models. Let `O ⊆ K` be a discrete valuation ring and `X` a smooth projective curve over `K`
with function field `F` (through a flat monomorphism `η : Spec F → X`).

* `SmoothProjCurve.NormalModel X O`: a normal model of `X` over `O`, an integral normal scheme,
  flat and projective over `O`, with generic fibre `X`.
* `NormalModel.IsComponentPoint 𝒳 ξ`: `ξ` is the generic point of an irreducible component of the
  special fibre.
* `NormalModel.IsComponentValuation 𝒳 η v ξ`: the valuation ring `v` of `F` is the local ring of
  `𝒳` at such a point `ξ`, in the form of `GoodModel.IsSpecialFibreValuation`.

A normal model is determined by these valuations, and every finite nonempty set of divisorial
valuations arises from one (J. Rüth, *Models of curves and valuations*, PhD thesis, Ulm, 2014,
Chapter 4); `Standard/CurveNormalModels.lean` states the pieces.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K]

/-- **A normal model** of the curve `X` over the valuation subring `O`: an integral normal scheme
`𝒳`, flat and projective over `Spec O`, with an isomorphism from its generic fibre to `X`. -/
structure SmoothProjCurve.NormalModel (X : SmoothProjCurve K) (O : ValuationSubring K) where
  /-- The model over `Spec O`. -/
  sch : Over (Spec (.of O))
  [flat : Flat sch.hom]
  [projective : IsProjective sch.hom]
  [integral : IsIntegral sch.left]
  /-- The local rings of `𝒳` are integrally closed. -/
  normal : ∀ x : sch.left, IsIntegrallyClosed (sch.left.presheaf.stalk x)
  /-- The generic fibre of `sch` is `X`. -/
  generic : (genericFibre O).obj sch ≅ X.toOver

attribute [instance] SmoothProjCurve.NormalModel.flat SmoothProjCurve.NormalModel.projective
  SmoothProjCurve.NormalModel.integral

namespace SmoothProjCurve.NormalModel

variable {X : SmoothProjCurve K} {O : ValuationSubring K} (𝒳 : X.NormalModel O)
  {F : Type} [Field F] [Algebra K F]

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

variable {F : Type} [Field F] [Algebra K F]

/-- The inclusion of a valuation subring `O` of `K` into a valuation subring `v` of `F` over it
is a local homomorphism. -/
theorem isLocalHom_integralMap_of_comap {O : ValuationSubring K} {v : ValuationSubring F}
    (hv : v.comap (algebraMap K F) = O) : IsLocalHom (integralMap hv) :=
  (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap K F) (integralMap hv)
    (fun _ => rfl)).mpr hv

/-- **`κ(v)` as an algebra over `κ(O)`**, for a valuation subring `v` of `F` over the valuation
subring `O` of `K`. -/
abbrev residueAlgebraOfComap {O : ValuationSubring K} {v : ValuationSubring F}
    (hv : v.comap (algebraMap K F) = O) : Algebra (ResidueField O) (ResidueField v) :=
  have := isLocalHom_integralMap_of_comap hv
  (ResidueField.map (integralMap hv)).toAlgebra

end SectionConjecture
