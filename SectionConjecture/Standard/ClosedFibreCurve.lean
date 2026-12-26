import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FiberDimension
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.GeometricDimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# The special fibre of a smooth proper model of a curve

For a discrete valuation ring `O` with residue field `κ` and a smooth proper model `𝒳` over `O`
of a curve, the special fibre `(closedFibre O).obj 𝒳.sch` is a smooth projective geometrically
integral curve over `κ` (`SmoothProjCurve.GoodModel.closedCurve`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover

variable {k : Type} [Field k] (O : ValuationSubring k)

local notation "κ" => IsLocalRing.ResidueField O

/-- The special fibre: base change along `Spec κ → Spec O`. It is `LocalCover.specialFibre`. -/
abbrev closedFibre : Over (Spec (.of O)) ⥤ Over (Spec (.of κ)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O κ)))

variable {O}

/-- Isomorphic schemes over a base have the same dimension. -/
theorem topologicalKrullDim_eq_of_iso {S : Scheme} {Y Y' : Over S} (e : Y ≅ Y') :
    topologicalKrullDim Y.left = topologicalKrullDim Y'.left :=
  IsHomeomorph.topologicalKrullDim_eq _ ((Over.forget _).mapIso e).hom.homeomorph.isHomeomorph

section FibreDimension

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness

/-- Base change of a fibre along an algebraic extension of the residue field keeps its
dimension (as `AV.topologicalKrullDim_pullback_residueField` in
`AbelianVarieties/SpecialPRank.lean`).
A private copy, because importing `SpecialPRank` brings Mathlib's scoped notation `γ`
(`CategoryTheory.MonObj`) into `JetSchemes.lean`, which binds `γ` under `open scoped MonObj`. -/
private theorem topologicalKrullDim_pullback_residueField' {S : Scheme.{0}} (A : Over S) (x : S)
    {K : Type} [Field K] [Algebra (S.residueField x) K]
    [Algebra.IsAlgebraic (S.residueField x) K] :
    topologicalKrullDim (pullback A.hom
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K)) ≫
        S.fromSpecResidueField x) : Scheme) = topologicalKrullDim (A.hom.fiber x) := by
  rw [← IsHomeomorph.topologicalKrullDim_eq _
    (pullbackLeftPullbackSndIso A.hom (S.fromSpecResidueField x) _).hom.homeomorph.isHomeomorph]
  exact GeometricDimension.Construction.topologicalKrullDim_algebraic_baseChange
    (K := S.residueField x) (L := K) (A.hom.fiberToSpecResidueField x)

/-- Base change along a field point `Spec K → S` has the dimension of the fibre at its image,
when `K` is algebraic over the residue field there (as `AV.topologicalKrullDim_pullback_eq_fiber`
in `AbelianVarieties/SpecialPRank.lean`).
A private copy, because importing `SpecialPRank` brings Mathlib's scoped notation `γ`
(`CategoryTheory.MonObj`) into `JetSchemes.lean`, which binds `γ` under `open scoped MonObj`. -/
private theorem topologicalKrullDim_pullback_eq_fiber' {S : Scheme.{0}} (A : Over S) {K : Type}
    [Field K] (j : Spec (.of K) ⟶ S)
    (h : letI := (S.descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField (j (IsLocalRing.closedPoint K))) K) :
    topologicalKrullDim (pullback A.hom j : Scheme) =
      topologicalKrullDim (A.hom.fiber (j (IsLocalRing.closedPoint K))) := by
  let := (S.descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
  have hj := (Scheme.SpecToEquivOfField K S).symm_apply_apply j
  conv_lhs => rw [← hj]
  exact topologicalKrullDim_pullback_residueField' A _

/-- The field map `κ(x) → K` of a field point `Spec K → Spec R` with image `x`, through which
`R → K` factors (as `AV.exists_descResidueField_comp` in `AbelianVarieties/SpecialPRank.lean`).
A private copy, because importing `SpecialPRank` brings Mathlib's scoped notation `γ`
(`CategoryTheory.MonObj`) into `JetSchemes.lean`, which binds `γ` under `open scoped MonObj`. -/
private theorem exists_descResidueField_comp' {R : CommRingCat.{0}} {K : Type} [Field K]
    (f : R ⟶ CommRingCat.of K) :
    ∃ ψ : R →+* (Spec R).residueField (Spec.map f (IsLocalRing.closedPoint K)),
      ((Spec R).descResidueField (Scheme.stalkClosedPointTo (Spec.map f))).hom.comp ψ =
        f.hom := by
  have hj : Spec.map ((Spec R).descResidueField (Scheme.stalkClosedPointTo (Spec.map f))) ≫
      (Spec R).fromSpecResidueField (Spec.map f (IsLocalRing.closedPoint K)) = Spec.map f :=
    (Scheme.SpecToEquivOfField K (Spec R)).symm_apply_apply (Spec.map f)
  refine ⟨(Spec.preimage ((Spec R).fromSpecResidueField _)).hom, ?_⟩
  have h := congrArg Spec.preimage hj
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
  exact congrArg CommRingCat.Hom.hom h

/-- **The special fibre of an abelian scheme has the dimension of its generic fibre**: both are
the fibres over the points of the connected `Spec O`, where the fibre dimension is locally
constant (openai/math, `FiberDimension.Construction.isLocallyConstant_fiberKrullDim`). -/
theorem topologicalKrullDim_closedFibre (A : Over (Spec (.of O))) [GrpObj A] [IsCommMonObj A]
    [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom] :
    topologicalKrullDim ((closedFibre O).obj A).left =
      topologicalKrullDim ((genericFibre O).obj A).left := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap O κ))
  let j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  have ht : topologicalKrullDim (pullback A.hom t : Scheme) =
      topologicalKrullDim (A.hom.fiber (t (IsLocalRing.closedPoint _))) := by
    refine topologicalKrullDim_pullback_eq_fiber' A t ?_
    obtain ⟨ψ, hψ⟩ := exists_descResidueField_comp' (CommRingCat.ofHom (algebraMap O κ))
    rw [CommRingCat.hom_ofHom] at hψ
    let := ((Spec (.of O)).descResidueField (Scheme.stalkClosedPointTo t)).hom.toAlgebra
    suffices hs : Function.Surjective
        (algebraMap ((Spec (.of O)).residueField (t (IsLocalRing.closedPoint _))) κ) by
      have := Algebra.isIntegral_of_surjective hs
      infer_instance
    intro y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨ψ a, RingHom.congr_fun hψ a⟩
  have hj : topologicalKrullDim (pullback A.hom j : Scheme) =
      topologicalKrullDim (A.hom.fiber (j (IsLocalRing.closedPoint _))) := by
    refine topologicalKrullDim_pullback_eq_fiber' A j ?_
    obtain ⟨ψ, hψ⟩ := exists_descResidueField_comp' (CommRingCat.ofHom (algebraMap O k))
    rw [CommRingCat.hom_ofHom] at hψ
    let := ((Spec (.of O)).descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
    suffices hs : Function.Surjective
        (algebraMap ((Spec (.of O)).residueField (j (IsLocalRing.closedPoint _))) k) by
      have := Algebra.isIntegral_of_surjective hs
      infer_instance
    intro y
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) y
    refine ⟨ψ a / ψ b, ?_⟩
    rw [map_div₀]
    exact congrArg₂ (· / ·) (RingHom.congr_fun hψ a) (RingHom.congr_fun hψ b)
  change topologicalKrullDim (pullback A.hom t : Scheme) =
    topologicalKrullDim (pullback A.hom j : Scheme)
  rw [ht, hj]
  exact (FiberDimension.Construction.isLocallyConstant_fiberKrullDim A
    ).apply_eq_of_preconnectedSpace _ _

end FibreDimension

/-- **The special fibre of a smooth proper model of a curve has dimension one.** The relative
dimension of the smooth morphism `𝒳 → Spec O` is locally constant on the connected `𝒳`
(openai/math, `Scheme.Hom.isLocallyConstant_rdim`), and it computes the dimension of each fibre,
which is connected and smooth over a field (`Scheme.Hom.rdim_eq_dim`). The generic fibre `X`
has dimension one. -/
theorem topologicalKrullDim_closedFibre_curve {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) :
    topologicalKrullDim ((closedFibre O).obj 𝒳.sch).left = 1 := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap O κ))
  let j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  have : ConnectedSpace 𝒳.sch.left :=
    GeometricallyConnected.connectedSpace 𝒳.sch.hom 𝒳.sch.hom.isOpenMap
  have : ConnectedSpace (pullback 𝒳.sch.hom t : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd 𝒳.sch.hom t)
  have : ConnectedSpace (pullback 𝒳.sch.hom j : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd 𝒳.sch.hom j)
  obtain ⟨y⟩ : Nonempty (pullback 𝒳.sch.hom t : Scheme) := inferInstance
  obtain ⟨w⟩ : Nonempty (pullback 𝒳.sch.hom j : Scheme) := inferInstance
  have h₀ := (pullback.snd 𝒳.sch.hom t).rdim_eq_dim y
  have h₁ := (pullback.snd 𝒳.sch.hom j).rdim_eq_dim w
  rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.sch.hom t)] at h₀
  rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.sch.hom j)] at h₁
  rw [𝒳.sch.hom.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _
    (pullback.fst 𝒳.sch.hom j w)] at h₀
  change topologicalKrullDim (pullback 𝒳.sch.hom t : Scheme) = 1
  rw [← h₀, h₁, ← X.dim_eq_one]
  exact topologicalKrullDim_eq_of_iso 𝒳.generic

/-- A smooth morphism with geometrically connected fibres has geometrically integral fibres: a
connected scheme smooth over a field is integral. -/
theorem geometricallyIntegral_of_smooth_connected {Y S : Scheme} (f : Y ⟶ S) [sm : Smooth f]
    [cg : GeometricallyConnected f] : GeometricallyIntegral f := by
  constructor
  intro K _ s W i q sq
  have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) sq sm
  have : ConnectedSpace W := cg.1 _ _ _ sq
  exact q.isIntegral_of_smooth

/-- **The special fibre `X₀` of a smooth proper model** of a curve, as a smooth projective
geometrically integral curve over the residue field: it is smooth and proper by base change, and
geometrically integral because it is smooth with geometrically connected fibres. -/
def _root_.SectionConjecture.SmoothProjCurve.GoodModel.closedCurve {X : SmoothProjCurve k}
    (𝒳 : X.GoodModel O) : SmoothProjCurve κ where
  toOver := (closedFibre O).obj 𝒳.sch
  smooth := inferInstanceAs (Smooth (pullback.snd 𝒳.sch.hom _))
  proper := inferInstanceAs (IsProper (pullback.snd 𝒳.sch.hom _))
  geometricallyIntegral := geometricallyIntegral_of_smooth_connected (pullback.snd 𝒳.sch.hom _)
  dim_eq_one := topologicalKrullDim_closedFibre_curve 𝒳

end SectionConjecture.LocalCover
