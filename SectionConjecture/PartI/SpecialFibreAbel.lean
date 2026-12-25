import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.RelativeJacobian
import SectionConjecture.Standard.NeronMapping
import SectionConjecture.Standard.SplitPlace
import SectionConjecture.Foundations.IntSubringDVR
import SectionConjecture.Phase2.Jacobians
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FiberDimension
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.GeometricDimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# The Abel map of good models on the special fibre

Draft §2, `intnorms.tex` l.3–9 ("by the Néron property `𝒜 = Pic⁰(𝒳/O_k)`"), the steps of
`GoodModels.exists_specialFibre_abel` (`GoodModelsSpecialFibre.lean`). Let `O` be a discrete
valuation ring with fraction field `k` and residue field `κ`, and `closedFibre O` the base change
to `κ`.

* `isDiscreteValuationRing_placeSubring_algebraMap`: for `k` finite over `ℚ_p`, `O_k` is a
  discrete valuation ring.
* `GoodModel.closedCurve`: the special fibre `X₀` of a smooth proper model of a curve is a smooth
  projective geometrically integral curve over `κ`.
* `exists_closedFibre_abel`: on the special fibre the Abel map of good models is an Abel–Jacobi
  map of `X₀`. The relative Jacobian `𝒥𝒳` of `𝒳`
  (`SmoothProjCurve.GoodModel.exists_relativeJacobian`) and `𝒜` are abelian schemes with
  isomorphic generic fibres, compatibly with the Abel maps, by uniqueness of Albanese maps. The
  Néron property extends this isomorphism over `O`, and on the special fibre the Abel map of `𝒥𝒳`
  is Albanese.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover

/-! ### `O_k` is a discrete valuation ring -/

section DVR

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **`O_k` is a discrete valuation ring** for `k` finite over `ℚ_p`: it is isomorphic to `O_E`
for the image `E ⊆ ℂ_p` of `k`, which is one (`CpExt.isDiscreteValuationRing_intSubring`). -/
theorem isDiscreteValuationRing_placeSubring_algebraMap :
    IsDiscreteValuationRing (placeSubring p (algebraMap k ℂ_[p])) := by
  let E : IntermediateField k ℂ_[p] := ⊥
  have hE : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : FiniteDimensional ℚ_[p] (E.restrictScalars ℚ_[p]) := hE
  have hD : IsDiscreteValuationRing (CpExt.intSubring p E) := by
    apply CpExt.isDiscreteValuationRing_intSubring (p := p) _ (E.restrictScalars ℚ_[p])
    intro x hx
    rw [Standard.norm_algebraMap_padic]
    exact ⟨_, Padic.norm_eq_zpow_neg_valuation hx⟩
  let g := IntermediateField.botEquiv k ℂ_[p]
  have key (y : E) : algebraMap k ℂ_[p] (g y) = y := by
    conv_rhs => rw [← g.symm_apply_apply y]
    rw [IntermediateField.botEquiv_symm]
    rfl
  let f : CpExt.intSubring p E ≃+* placeSubring p (algebraMap k ℂ_[p]) :=
    { toFun y := ⟨g y.1, by
        change algebraMap k ℂ_[p] (g y.1) ∈ PadicComplexInt p
        rw [key]
        exact y.2⟩
      invFun x := ⟨g.symm x.1, by
        change ((g.symm x.1 : E) : ℂ_[p]) ∈ PadicComplexInt p
        rw [← key, AlgEquiv.apply_symm_apply]
        exact x.2⟩
      left_inv y := Subtype.ext (g.symm_apply_apply y.1)
      right_inv x := Subtype.ext (g.apply_symm_apply x.1)
      map_mul' y y' := Subtype.ext (map_mul g y.1 y'.1)
      map_add' y y' := Subtype.ext (map_add g y.1 y'.1) }
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing f

end DVR

/-! ### Fibres over a valuation ring -/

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

/-- **A rational point of `X` reduces to a point of `X₀`**: it extends to `Spec O → 𝒳` by the
valuative criterion, and restricts to `Spec κ`. -/
theorem exists_point_closedFibre {X : SmoothProjCurve k} (𝒳 : X.GoodModel O)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) :
    Nonempty (𝟙_ (Over (Spec (.of κ))) ⟶ (closedFibre O).obj 𝒳.sch) := by
  have hp : ValuativeCriterion 𝒳.sch.hom := by
    have h : IsProper 𝒳.sch.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let xg := x ≫ 𝒳.generic.inv
  have hxg : xg.left ≫ pullback.snd 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O k))) = 𝟙 _ := Over.w xg
  let sq : ValuativeCommSq 𝒳.sch.hom :=
    { R := O
      K := k
      i₁ := xg.left ≫ pullback.fst _ _
      i₂ := 𝟙 _
      commSq := ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hxg,
        Category.comp_id]⟩ }
  obtain ⟨u⟩ := hp sq
  let l := u.default.l
  have hl : l ≫ 𝒳.sch.hom = 𝟙 _ := u.default.fac_right
  exact ⟨Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap O κ)) ≫ l) (𝟙 _)
    (by rw [Category.assoc, hl, Category.comp_id, Category.id_comp])) (pullback.lift_snd _ _ _)⟩

/-! ### Albanese maps and translations -/

section Albanese

variable {K : Type} [Field K]

/-- The Albanese property is transported along an isomorphism of the source. -/
private theorem isAlbanese_iso_comp {Y Y' : Over (Spec (.of K))} (e : Y' ≅ Y)
    {y : 𝟙_ (Over (Spec (.of K))) ⟶ Y} {J : AbelianVariety K} {a : Y ⟶ J.toOver}
    (h : AbelianVariety.IsAlbanese y a) : AbelianVariety.IsAlbanese (y ≫ e.inv) (e.hom ≫ a) where
  comp_eq_one := by rw [Category.assoc, e.inv_hom_id_assoc, h.comp_eq_one]
  existsUnique_fac A f hf := by
    obtain ⟨φ, hφ, huniq⟩ := h.existsUnique_fac A (e.inv ≫ f) (by rwa [← Category.assoc])
    refine ⟨φ, ?_, fun ψ hψ => huniq ψ ?_⟩
    · dsimp only
      rw [Category.assoc, hφ, e.hom_inv_id_assoc]
    · dsimp only at hψ ⊢
      rw [← hψ, Category.assoc, e.inv_hom_id_assoc]

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {M : C} [GrpObj M]

/-- Translation `x ↦ x * c` of a group object by a point `c`. -/
def translateIso (c : 𝟙_ C ⟶ M) : M ≅ M where
  hom := 𝟙 M * (toUnit M ≫ c)
  inv := 𝟙 M / (toUnit M ≫ c)
  hom_inv_id := by
    rw [GrpObj.comp_div, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit M),
      mul_div_cancel_right]
  inv_hom_id := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit M),
      div_mul_cancel]

/-- A morphism `f` is its translate `f / (toUnit _ ≫ c)` followed by the translation by `c`. -/
theorem div_comp_translateIso {Y : C} (f : Y ⟶ M) (c : 𝟙_ C ⟶ M) :
    (f / (toUnit Y ≫ c)) ≫ (translateIso c).hom = f := by
  change _ ≫ (𝟙 M * (toUnit M ≫ c)) = f
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit M),
    div_mul_cancel]

end Albanese

/-! ### The Abel map on the special fibre -/

variable [IsDiscreteValuationRing O] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem)
  (z : X.Point k)

/-- **On the special fibre the Abel map of the good models is an Abel–Jacobi map of `X₀`.** -/
theorem exists_closedFibre_abel (𝒢 : GoodModels 𝒥 z O) :
    ∃ (X₀ : SmoothProjCurve κ) (𝒥₀ : JacobianData κ X₀) (z₀ : X₀.Point κ)
      (e : (closedFibre O).obj 𝒢.curve.sch ≅ X₀.baseChange κ)
      (e' : (closedFibre O).obj 𝒢.jac.sch ≅ (𝒥₀.J.baseChange κ).toOver),
      𝒥₀.J.dim = 𝒥.J.dim ∧
        (closedFibre O).map 𝒢.abel = e.hom ≫ 𝒥₀.abelJacobi κ z₀ ≫ e'.inv := by
  -- The relative Jacobian `𝒥𝒳` of `𝒳`, through the point `z` of `X`.
  obtain ⟨𝒥𝒳, _, _, _, _, _, a, P, i, P₀, i₀, hgen, hspec⟩ :=
    𝒢.curve.exists_relativeJacobian (z ≫ (curveSelfIso (X := X)).hom)
  -- The generic fibres: `a` and the Abel map are Albanese at `z`.
  let e₁ : (genericFibre O).obj 𝒢.curve.sch ≅ X.baseChange k :=
    𝒢.curve.generic ≪≫ (curveSelfIso (X := X)).symm
  let zK : 𝟙_ (Over (Spec (.of k))) ⟶ (genericFibre O).obj 𝒢.curve.sch := z ≫ e₁.inv
  obtain ⟨b, hb⟩ : ∃ b, b = (genericFibre O).map a ≫ i.hom := ⟨_, rfl⟩
  have hbK := hgen zK
  rw [← hb] at hbK
  have h₁ := isAlbanese_iso_comp e₁ (𝒥.isAlbanese k z)
  let θ := h₁.uniqueUpToIso hbK
  have hθ : e₁.hom ≫ 𝒥.abelJacobi k z ≫ (AbelianVariety.isoToOver θ).hom =
      b / (toUnit _ ≫ zK ≫ b) := by
    rw [AbelianVariety.isoToOver_hom, ← Category.assoc]
    exact h₁.comp_uniqueUpToIso_hom hbK
  -- The identification of generic fibres `𝒥𝒳_k ≅ 𝒜_k` carrying `a` to the Abel map.
  let φK : (genericFibre O).obj 𝒥𝒳 ≅ (genericFibre O).obj 𝒢.jac.sch :=
    i ≪≫ (translateIso (zK ≫ b)).symm ≪≫ (AbelianVariety.isoToOver θ).symm ≪≫ jacSelfIso 𝒥 ≪≫
      𝒢.jac.generic.symm
  have hφK : (genericFibre O).map a ≫ φK.hom = (genericFibre O).map 𝒢.abel := by
    have h₂ : b ≫ (translateIso (zK ≫ b)).inv ≫ (AbelianVariety.isoToOver θ).inv =
        e₁.hom ≫ 𝒥.abelJacobi k z := by
      have h₃ : b ≫ (translateIso (zK ≫ b)).inv = b / (toUnit _ ≫ zK ≫ b) := by
        rw [Iso.comp_inv_eq, div_comp_translateIso]
      rw [← Category.assoc, h₃, ← hθ]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_mono 𝒢.jac.generic.hom, 𝒢.abel_generic]
    change (genericFibre O).map a ≫ (i.hom ≫ (translateIso (zK ≫ b)).inv ≫
      (AbelianVariety.isoToOver θ).inv ≫ (jacSelfIso 𝒥).hom ≫ 𝒢.jac.generic.inv) ≫
        𝒢.jac.generic.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc ((genericFibre O).map a), ← hb, reassoc_of% h₂]
    simp [e₁]
  -- The Néron property extends `φK` to an isomorphism `𝒥𝒳 ≅ 𝒜`.
  obtain ⟨φ, hφ⟩ := Standard.surjective_genericFibre_map_of_abelianScheme 𝒥𝒳 𝒢.jac.sch φK.hom
  obtain ⟨ψ, hψ⟩ := Standard.surjective_genericFibre_map_of_abelianScheme 𝒢.jac.sch 𝒥𝒳 φK.inv
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := k)
    rw [Functor.map_comp, hφ, hψ, φK.hom_inv_id, CategoryTheory.Functor.map_id]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := k)
    rw [Functor.map_comp, hφ, hψ, φK.inv_hom_id, CategoryTheory.Functor.map_id]
  let Φ : 𝒥𝒳 ≅ 𝒢.jac.sch := ⟨φ, ψ, hφψ, hψφ⟩
  have habel : a ≫ φ = 𝒢.abel := by
    apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := k)
    rw [Functor.map_comp, hφ, hφK]
  -- The special fibre: `a` is Albanese at a reduced point `y₀`.
  obtain ⟨y₀⟩ := exists_point_closedFibre 𝒢.curve (z ≫ (curveSelfIso (X := X)).hom)
  let X₀ := 𝒢.curve.closedCurve
  let 𝒥₀ := (Phase2.jacobiansExist κ X₀).some
  let e : (closedFibre O).obj 𝒢.curve.sch ≅ X₀.baseChange κ := (baseChangeSelfIso X₀.toOver).symm
  let z₀ : X₀.Point κ := y₀ ≫ e.hom
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = (closedFibre O).map a ≫ i₀.hom := ⟨_, rfl⟩
  have hb₀' := hspec y₀
  rw [← hb₀] at hb₀'
  have h₀ : AbelianVariety.IsAlbanese y₀ (e.hom ≫ 𝒥₀.abelJacobi κ z₀) := by
    convert isAlbanese_iso_comp e (𝒥₀.isAlbanese κ z₀) using 1
    simp [z₀]
  let θ₀ := h₀.uniqueUpToIso hb₀'
  have hθ₀ : e.hom ≫ 𝒥₀.abelJacobi κ z₀ ≫ (AbelianVariety.isoToOver θ₀).hom =
      b₀ / (toUnit _ ≫ y₀ ≫ b₀) := by
    rw [AbelianVariety.isoToOver_hom, ← Category.assoc]
    exact h₀.comp_uniqueUpToIso_hom hb₀'
  let e' : (closedFibre O).obj 𝒢.jac.sch ≅ (𝒥₀.J.baseChange κ).toOver :=
    ((AbelianVariety.isoToOver θ₀) ≪≫ translateIso (y₀ ≫ b₀) ≪≫ i₀.symm ≪≫
      (closedFibre O).mapIso Φ).symm
  refine ⟨X₀, 𝒥₀, z₀, e, e', ?_, ?_⟩
  · calc 𝒥₀.J.dim = topologicalKrullDim (𝒥₀.J.baseChange κ).toOver.left :=
          (topologicalKrullDim_eq_of_iso (baseChangeSelfIso 𝒥₀.J.toOver)).symm
      _ = topologicalKrullDim ((closedFibre O).obj 𝒢.jac.sch).left :=
          (topologicalKrullDim_eq_of_iso e').symm
      _ = topologicalKrullDim ((genericFibre O).obj 𝒢.jac.sch).left :=
          topologicalKrullDim_closedFibre _
      _ = 𝒥.J.dim := topologicalKrullDim_eq_of_iso 𝒢.jac.generic
  · rw [← habel, Functor.map_comp]
    change _ = e.hom ≫ 𝒥₀.abelJacobi κ z₀ ≫ (AbelianVariety.isoToOver θ₀).hom ≫
      (translateIso (y₀ ≫ b₀)).hom ≫ i₀.inv ≫ (closedFibre O).map φ
    rw [reassoc_of% hθ₀, reassoc_of% div_comp_translateIso, hb₀, Category.assoc,
      Iso.hom_inv_id_assoc]

end SectionConjecture.LocalCover
