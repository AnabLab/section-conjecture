import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.ClosedFibreCurve
import SectionConjecture.Standard.RelativeJacobian
import SectionConjecture.PartI.SpecialFibreAbelInertia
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
  map of `X₀`, when `κ` is perfect. The Abel map of `𝒜` is Albanese on the special fibre
  (`GoodModels.isAlbanese_closedFibre`: over the valuation ring of the inertia field, the Néron
  property identifies `𝒜` with the relative Jacobian of `𝒳`), and Albanese varieties are unique.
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

variable {O}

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
theorem exists_closedFibre_abel [PerfectField κ] (𝒢 : GoodModels 𝒥 z O) :
    ∃ (X₀ : SmoothProjCurve κ) (𝒥₀ : JacobianData κ X₀) (z₀ : X₀.Point κ)
      (e : (closedFibre O).obj 𝒢.curve.sch ≅ X₀.baseChange κ)
      (e' : (closedFibre O).obj 𝒢.jac.sch ≅ (𝒥₀.J.baseChange κ).toOver),
      𝒥₀.J.dim = 𝒥.J.dim ∧
        (closedFibre O).map 𝒢.abel = e.hom ≫ 𝒥₀.abelJacobi κ z₀ ≫ e'.inv := by
  -- The special fibre: the Abel map is Albanese at a reduced point `y₀`, through the inertia
  -- field (`GoodModels.isAlbanese_closedFibre`).
  obtain ⟨y₀⟩ := exists_point_closedFibre 𝒢.curve (z ≫ (curveSelfIso (X := X)).hom)
  let X₀ := 𝒢.curve.closedCurve
  let 𝒥₀ := (Phase2.jacobiansExist κ X₀).some
  let e : (closedFibre O).obj 𝒢.curve.sch ≅ X₀.baseChange κ := (baseChangeSelfIso X₀.toOver).symm
  let z₀ : X₀.Point κ := y₀ ≫ e.hom
  let i₀ : (closedFibre O).obj 𝒢.jac.sch ≅ (closedFibreAbelianVariety O 𝒢.jac.sch).toOver :=
    Iso.refl _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = (closedFibre O).map 𝒢.abel ≫ i₀.hom := ⟨_, rfl⟩
  have hb₀' := 𝒢.isAlbanese_closedFibre 𝒥 z i₀ y₀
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
    ((AbelianVariety.isoToOver θ₀) ≪≫ translateIso (y₀ ≫ b₀) ≪≫ i₀.symm).symm
  refine ⟨X₀, 𝒥₀, z₀, e, e', ?_, ?_⟩
  · calc 𝒥₀.J.dim = topologicalKrullDim (𝒥₀.J.baseChange κ).toOver.left :=
          (topologicalKrullDim_eq_of_iso (baseChangeSelfIso 𝒥₀.J.toOver)).symm
      _ = topologicalKrullDim ((closedFibre O).obj 𝒢.jac.sch).left :=
          (topologicalKrullDim_eq_of_iso e').symm
      _ = topologicalKrullDim ((genericFibre O).obj 𝒢.jac.sch).left :=
          topologicalKrullDim_closedFibre _
      _ = 𝒥.J.dim := topologicalKrullDim_eq_of_iso 𝒢.jac.generic
  · change _ = e.hom ≫ 𝒥₀.abelJacobi κ z₀ ≫ (AbelianVariety.isoToOver θ₀).hom ≫
      (translateIso (y₀ ≫ b₀)).hom ≫ i₀.inv
    rw [reassoc_of% hθ₀, reassoc_of% div_comp_translateIso, hb₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end SectionConjecture.LocalCover
