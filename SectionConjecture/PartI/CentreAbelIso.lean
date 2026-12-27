import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.TensorCentre
import SectionConjecture.Standard.AbelJacobiTheorem

/-!
# Function fields of a base-changed curve, and Abel–Jacobi values over the base

Let `X` be a curve over `K` with generic point `ξ : Spec E → X`, and `Ω ⊇ K` a field. This file
prepares `SplitLocal.exists_abelIso_centreAbel` (`CentreAbel.lean`):

* `exists_ringEquiv_of_flat_mono`: two flat monomorphisms from spectra of fields to an integral
  scheme differ by an isomorphism of the fields;
* `exists_isFractionRing_tensor`: every function field `F_X` of `X_Ω`, given by a flat monomorphism
  `η : Spec F_X → X_Ω`, is a fraction field of `Ω ⊗_K E`, in such a way that `η` is the generic
  point `ConstantExtension.tensorGenericPoint ξ`;
* `SplitLocal.exists_abelValue_eq`: the values over `K` of the Abel embedding based at `z ∈ X(K)` at
  points of `X(Ω)` are the values of the Abel–Jacobi map of `X_Ω` based at `z`;
* `SplitLocal.map_abelValue`: they are natural in the field of values.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace SectionConjecture

/-- Two flat monomorphisms from spectra of fields to an integral scheme (two presentations of its
generic point) differ by an isomorphism of the fields. -/
theorem exists_ringEquiv_of_flat_mono {F F' : Type} [Field F] [Field F'] {Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] (ξ : Spec (.of F) ⟶ Y) (η : Spec (.of F') ⟶ Y)
    [Flat ξ] [Mono ξ] [Flat η] [Mono η] :
    ∃ e : F ≃+* F', Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ξ = η := by
  obtain ⟨u, hu, hξ⟩ := SmoothProjCurve.exists_stalk_spec_map ξ
  obtain ⟨v, hv, hη⟩ := SmoothProjCurve.exists_stalk_spec_map η
  let a := RingEquiv.ofBijective u.hom (isIso_SpecMap_iff.mp hu)
  let b := RingEquiv.ofBijective v.hom (isIso_SpecMap_iff.mp hv)
  refine ⟨a.symm.trans b, ?_⟩
  rw [← hξ, ← Spec.map_comp_assoc, ← hη]
  congr 2
  ext x
  exact congrArg b (a.symm_apply_apply x)

variable {K : Type} [Field K] {X : SmoothProjCurve K} {Ω : Type} [Field Ω] [Algebra K Ω]

/-- **A function field of `X_Ω` is a fraction field of `Ω ⊗_K K(X)`**, compatibly with the generic
points: for flat monomorphisms `ξ : Spec E → X` and `η : Spec F_X → X_Ω`, there is an algebra
structure of `Ω ⊗_K E` on `F_X` that makes `F_X` its fraction field and `η` the generic point
`tensorGenericPoint ξ`. -/
theorem exists_isFractionRing_tensor {E : Type} [Field E] [Algebra K E]
    (ξ : SAV.spec K E ⟶ X.toOver) (hflat : Flat ξ.left) (hmono : Mono ξ.left)
    {FX : Type} [Field FX] [Algebra Ω FX] (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω)
    (hηX : Flat ηX.left ∧ Mono ηX.left) :
    ∃ (_ : Algebra (Ω ⊗[K] E) FX) (_ : IsScalarTower Ω (Ω ⊗[K] E) FX)
      (_ : IsFractionRing (Ω ⊗[K] E) FX), ConstantExtension.tensorGenericPoint ξ = ηX := by
  have := X.isDomain_tensor ξ hflat hmono Ω
  let L := FractionRing (Ω ⊗[K] E)
  let ξ' : SAV.spec Ω L ⟶ X.baseChange Ω := ConstantExtension.tensorGenericPoint ξ
  have : Flat ξ'.left := ConstantExtension.tensorGenericPoint_flat ξ hflat
  have : Mono ξ'.left := ConstantExtension.tensorGenericPoint_mono ξ hmono
  have := hηX.1
  have := hηX.2
  let Y := X.baseChangeModel Ω
  have hY : AlgebraicGeometry.IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsIntegral (X.baseChange Ω).left := hY
  obtain ⟨e, he⟩ := exists_ringEquiv_of_flat_mono (F := L) (F' := FX) ξ'.left ηX.left
  -- `e` is `Ω`-linear, since both generic points are morphisms over `Ω`
  have hΩ : (e : L →+* FX).comp (algebraMap Ω L) = algebraMap Ω FX := by
    have h : Spec.map (CommRingCat.ofHom (algebraMap Ω L) ≫ CommRingCat.ofHom e.toRingHom) =
        Spec.map (CommRingCat.ofHom (algebraMap Ω FX)) := by
      rw [Spec.map_comp]
      have h₁ : ξ'.left ≫ (X.baseChange Ω).hom = Spec.map (CommRingCat.ofHom (algebraMap Ω L)) :=
        Over.w ξ'
      have h₂ : ηX.left ≫ (X.baseChange Ω).hom = Spec.map (CommRingCat.ofHom (algebraMap Ω FX)) :=
        Over.w ηX
      rw [← h₁, ← h₂, ← he, Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let i : Algebra (Ω ⊗[K] E) FX := ((e : L →+* FX).comp (algebraMap (Ω ⊗[K] E) L)).toAlgebra
  have ht : IsScalarTower Ω (Ω ⊗[K] E) FX := .of_algebraMap_eq fun c ↦ by
    change _ = e (algebraMap (Ω ⊗[K] E) L (algebraMap Ω (Ω ⊗[K] E) c))
    rw [← IsScalarTower.algebraMap_apply Ω (Ω ⊗[K] E) L]
    exact (RingHom.congr_fun hΩ c).symm
  have hf : IsFractionRing (Ω ⊗[K] E) FX :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl : L ≃ₐ[Ω ⊗[K] E] FX)
  refine ⟨i, ht, hf, Over.OverMorphism.ext ?_⟩
  rw [← he]
  change Spec.map (CommRingCat.ofHom ((e : L →+* FX).comp (algebraMap (Ω ⊗[K] E) L))) ≫ _ =
    Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (Ω ⊗[K] E) L)) ≫ _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rfl

namespace SplitLocal

variable (𝒥 : X.AbelJacobiSystem) (z : X.Point K)

/-- **Abel values over the base.** For `z ∈ X(K)`, let `q ∈ X(Ω)` be its image. For `w ∈ X(Ω)`, the
value `ι_z(w) ∈ J(Ω)` of the Abel embedding over `K` is the value at `w` of the Abel–Jacobi map of
`X_Ω` based at `q` (`AbelJacobiSystem.abelJacobi_baseChange`). -/
theorem exists_abelValue_eq : ∃ q : SAV.spec K Ω ⟶ X.toOver, ∀ w : SAV.spec K Ω ⟶ X.toOver,
    abelValue 𝒥 z (w ≫ (LocalCover.curveSelfIso (X := X)).inv) =
      SectionConjecture.abelValue (ofTC 𝒥.J) (𝒥.abelJacobi Ω (X.rationalPointOfSpec q))
        (AlgHom.id K Ω) w := by
  let i : K →ₐ[K] Ω := Algebra.ofId K Ω
  have hz : z.left ≫ pullback.snd X.toOver.hom (SAV.spec K K).hom = 𝟙 _ := Over.w z
  have hK : (SAV.spec K K).hom = 𝟙 _ := spec_algebraMap_self
  let q : SAV.spec K Ω ⟶ X.toOver := Over.homMk
    (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ z.left ≫
      pullback.fst X.toOver.hom (SAV.spec K K).hom) (by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hz, hK]
    exact Category.comp_id _)
  refine ⟨q, fun w ↦ ?_⟩
  have hy : (X.rationalPointOfSpec q).left ≫ SmoothProjCurve.baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ z.left := by
    rw [SmoothProjCurve.rationalPointOfSpec_left]
    apply pullback.hom_ext
    · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, pullback.map, Category.assoc,
        pullback.lift_fst, Category.comp_id]
      rfl
    · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, pullback.map, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, SAV.specMap_id, Over.id_left]
      erw [hz]
      rfl
  have h := 𝒥.abelJacobi_baseChange K Ω i _ _ hy
  have hw : (w ≫ (LocalCover.curveSelfIso (X := X)).inv).left =
      baseChangePoint (AlgHom.id K Ω) w ≫ SmoothProjCurve.baseChangeProj X.toOver i := by
    have h₁ : (LocalCover.curveSelfIso (X := X)).inv.left ≫
        pullback.fst X.toOver.hom (SAV.spec K K).hom = 𝟙 _ :=
      congrArg Over.Hom.left (LocalCover.curveSelfIso (X := X)).inv_hom_id
    have h₂ : (LocalCover.curveSelfIso (X := X)).inv.left ≫
        pullback.snd X.toOver.hom (SAV.spec K K).hom = X.toOver.hom :=
      Over.w (LocalCover.curveSelfIso (X := X)).inv
    rw [Over.comp_left]
    apply pullback.hom_ext
    · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, pullback.map, Category.assoc,
        pullback.lift_fst, Category.comp_id]
      exact (congrArg (w.left ≫ ·) h₁).trans (Category.comp_id _)
    · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, pullback.map, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, SAV.specMap_id, Over.id_left]
      exact ((congrArg (w.left ≫ ·) h₂).trans (Over.w w)).trans (Category.id_comp _).symm
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  change (w ≫ (LocalCover.curveSelfIso (X := X)).inv).left ≫ (𝒥.abelJacobi K z).left ≫
      SmoothProjCurve.baseChangeFst 𝒥.J K =
    baseChangePoint (AlgHom.id K Ω) w ≫ (𝒥.abelJacobi Ω _).left ≫
      SmoothProjCurve.baseChangeFst 𝒥.J Ω
  rw [hw, Category.assoc, h]

/-- The Abel values of points of `X` are natural in the field of values. -/
theorem map_abelValue {Ω' : Type} [Field Ω'] [Algebra K Ω'] (σ : Ω →ₐ[K] Ω')
    (x : SAV.spec K Ω ⟶ X.baseChange K) :
    (ofTC 𝒥.J).map σ (abelValue 𝒥 z x) = abelValue 𝒥 z (SAV.specMap σ ≫ x) :=
  congrArg Additive.ofMul (Category.assoc _ _ _).symm

end SplitLocal

end SectionConjecture
