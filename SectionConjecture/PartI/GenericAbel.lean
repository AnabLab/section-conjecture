import OAI.NumberTheory.ShaAV.Statement.Spec
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Foundations.Jacobian
import SectionConjecture.PartI.PointSectionSurj

/-!
# Generic values of Abel maps

For the pointed covers in Lemma 9.3 (`lem:fibre`), use the generic point as a rational
base point over the function field. This fixes a morphism over that field. Subtract
the value of this same morphism at a geometric constant point.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV

noncomputable section

/-- An `L`-point of the base change `Y_E`, obtained from a `K`-morphism
`Spec L → Y` and a `K`-embedding `E → L`. -/
def baseChangePoint {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {Y : Over (Spec (.of K))} (ι : E →ₐ[K] L) (y : spec K L ⟶ Y) :
    Spec (.of L) ⟶ ((baseChangeOver K E).obj Y).left :=
  pullback.lift y.left (specMap ι).left (y.w.trans (specMap ι).w.symm)

/-- Evaluation of a morphism between base changes, followed by projection to the target
over the ground field. -/
def baseChangeValue {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {Y Z : Over (Spec (.of K))} (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj Z)
    (ι : E →ₐ[K] L) (y : spec K L ⟶ Y) : spec K L ⟶ Z :=
  Over.homMk (baseChangePoint ι y ≫ φ.left ≫
      pullback.fst Z.hom (Spec.map (CommRingCat.ofHom (algebraMap K E)))) (by
    have h : φ.left ≫ pullback.snd Z.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) =
        pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) := Over.w φ
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h, baseChangePoint,
      pullback.lift_snd_assoc]
    exact (specMap ι).w)

private def baseChangeProjection {K E L : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [Algebra K L] (Y : Over (Spec (.of K))) (ι : E →ₐ[K] L) :
    ((baseChangeOver K L).obj Y).left ⟶ ((baseChangeOver K E).obj Y).left :=
  pullback.lift (pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫ (specMap ι).left) (by
      have h : (specMap ι).left ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
          Spec.map (CommRingCat.ofHom (algebraMap K L)) := (specMap ι).w
      rw [Category.assoc, h]
      exact pullback.condition)

/-- Extend a morphism over `E` to a field `L` with a specified embedding of `E`. -/
def baseChangeMorphism {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {Y Z : Over (Spec (.of K))} (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj Z)
    (ι : E →ₐ[K] L) : (baseChangeOver K L).obj Y ⟶ (baseChangeOver K L).obj Z :=
  Over.homMk
    (pullback.lift
      (baseChangeProjection Y ι ≫ φ.left ≫
        pullback.fst Z.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))))
      (pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (by
        have hφ : φ.left ≫ pullback.snd Z.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) =
            pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K E))) := Over.w φ
        have hι : (specMap ι).left ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
            Spec.map (CommRingCat.ofHom (algebraMap K L)) := (specMap ι).w
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hφ,
          baseChangeProjection, pullback.lift_snd_assoc, Category.assoc, hι]))
    (pullback.lift_snd _ _ _)

/-- Evaluation after base changing a morphism uses the composite field embedding. -/
theorem baseChangeValue_baseChangeMorphism {K E L L' : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [Algebra K L] [Field L'] [Algebra K L'] {Y Z : Over (Spec (.of K))}
    (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj Z)
    (ι : E →ₐ[K] L) (j : L →ₐ[K] L') (y : spec K L' ⟶ Y) :
    baseChangeValue (baseChangeMorphism φ ι) j y = baseChangeValue φ (j.comp ι) y := by
  have hy : baseChangePoint j y ≫ baseChangeProjection Y ι = baseChangePoint (j.comp ι) y := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangeProjection, baseChangePoint, pullback.lift_fst]
    · simp only [Category.assoc, baseChangeProjection, baseChangePoint, pullback.lift_snd,
        pullback.lift_snd_assoc, specMap_comp, Over.comp_left]
  ext1
  simp only [baseChangeValue, Over.homMk_left, baseChangeMorphism, pullback.lift_fst,
    ← Category.assoc, hy]

/-- Evaluation is natural in the field of the point for compatible embeddings of the base. -/
theorem specMap_comp_baseChangeValue {K E L L' : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [Algebra K L] [Field L'] [Algebra K L'] {Y Z : Over (Spec (.of K))}
    (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj Z) (ι : E →ₐ[K] L)
    (ι' : E →ₐ[K] L') (f : L →ₐ[K] L') (hf : f.comp ι = ι') (y : spec K L ⟶ Y) :
    specMap f ≫ baseChangeValue φ ι y = baseChangeValue φ ι' (specMap f ≫ y) := by
  subst ι'
  have hp : (specMap f).left ≫ baseChangePoint ι y =
      baseChangePoint (f.comp ι) (specMap f ≫ y) := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangePoint, baseChangePoint, pullback.lift_fst, pullback.lift_fst]
      rfl
    · rw [Category.assoc, baseChangePoint, baseChangePoint, pullback.lift_snd, pullback.lift_snd,
        specMap_comp]
      rfl
  ext1
  simp only [baseChangeValue, Over.comp_left, Over.homMk_left, ← hp, Category.assoc]

/-- The value of an `E`-morphism `Y_E → J_E` at an `L`-point, as an `L`-point of `J`. -/
def abelValue {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L]
    (J : SAV.AbVar K) {Y : Over (Spec (.of K))}
    (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj J.sch) (ι : E →ₐ[K] L)
    (y : spec K L ⟶ Y) : J.Point L :=
  Additive.ofMul (baseChangeValue φ ι y)

/-- The Abel value of a base-changed morphism uses the composite field embedding. -/
theorem abelValue_baseChangeMorphism {K E L L' : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [Algebra K L] [Field L'] [Algebra K L'] (J : SAV.AbVar K)
    {Y : Over (Spec (.of K))}
    (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj J.sch)
    (ι : E →ₐ[K] L) (j : L →ₐ[K] L') (y : spec K L' ⟶ Y) :
    abelValue J (baseChangeMorphism φ ι) j y = abelValue J φ (j.comp ι) y :=
  congrArg Additive.ofMul (baseChangeValue_baseChangeMorphism φ ι j y)

/-- The map of abelian-variety points commutes with evaluation. -/
theorem map_abelValue {K E L L' : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [Algebra K L] [Field L'] [Algebra K L']
    (J : SAV.AbVar K) {Y : Over (Spec (.of K))}
    (φ : (baseChangeOver K E).obj Y ⟶ (baseChangeOver K E).obj J.sch)
    (ι : E →ₐ[K] L) (ι' : E →ₐ[K] L') (f : L →ₐ[K] L') (hf : f.comp ι = ι')
    (y : spec K L ⟶ Y) :
    J.map f (abelValue J φ ι y) = abelValue J φ ι' (specMap f ≫ y) :=
  congrArg Additive.ofMul (specMap_comp_baseChangeValue φ ι ι' f hf y)

/-- View a point over `Spec E` of the original curve as a rational point of the base change. -/
def SmoothProjCurve.rationalPointOfSpec {K E : Type} [Field K] [Field E] [Algebra K E]
    (X : SmoothProjCurve K) (y : spec K E ⟶ X.toOver) : X.Point E :=
  Over.homMk (pullback.lift y.left (𝟙 _) (by rw [Category.id_comp]; exact y.w))
    (pullback.lift_snd _ _ _)

/-- The underlying morphism of the relative rational point is the pullback lift
along the identity embedding. -/
theorem SmoothProjCurve.rationalPointOfSpec_left {K E : Type} [Field K] [Field E] [Algebra K E]
    (X : SmoothProjCurve K) (y : spec K E ⟶ X.toOver) :
    (X.rationalPointOfSpec y).left = baseChangePoint (AlgHom.id K E) y := by
  simp only [rationalPointOfSpec, Over.homMk_left, baseChangePoint, specMap_id, Over.id_left]
  rfl

/-- The Albanese map over the function field `E`, pointed at its generic point on the curve. -/
def JacobianData.genericAbel {K E : Type} [Field K] [Field E] [Algebra K E]
    {X : SmoothProjCurve K} (jd : JacobianData K X) (η : spec K E ⟶ X.toOver) :
    (baseChangeOver K E).obj X.toOver ⟶ (baseChangeOver K E).obj (ofTC jd.J).sch :=
  jd.abelJacobi E (X.rationalPointOfSpec η)

/-- An affine chart through the image of the given point has a closed point finite over the ground
field, which gives a point over the algebraic closure of the ground field. -/
theorem SmoothProjCurve.exists_kbar_point {K F E : Type} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) :
    Nonempty (spec K (Kbar K F) ⟶ X.toOver) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨R, _, _, j, _, q, _⟩ := SAV.exists_spec_patch (X := X.toOver) (η.left (IsLocalRing.closedPoint E))
  have : Algebra.FiniteType K R := SAV.finiteType_patch j
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨q⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (R ⧸ m) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  exact ⟨specMap ((IsAlgClosed.lift (M := Kbar K F) (R := K) (S := R ⧸ m)).comp
    (Ideal.Quotient.mkₐ K m)) ≫ j⟩

/-- The difference between the generic value of the Abel map and its value at a
geometric base point. Both evaluations use the same morphism defined over `E`. -/
def genericAbelDifference {K F E : Type} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] (X : SmoothProjCurve K) (J : SAV.AbVar K)
    (φ : (baseChangeOver K E).obj X.toOver ⟶ (baseChangeOver K E).obj J.sch)
    (ι : E →ₐ[K] Ω F) (η : spec K E ⟶ X.toOver) (q : spec K (Kbar K F) ⟶ X.toOver) :
    J.Point (Ω F) :=
  abelValue J φ ι (specMap ι ≫ η) - abelValue J φ ι (specMap (Kbar K F).val ≫ q)

/-- If two constant geometric points have Abel values differing by a constant, any
Galois element fixing the field of definition of the Abel map translates its generic
value relative to the chosen base point by a constant. -/
theorem map_genericAbelDifference_of_fixingSubgroup
    {K F : Type} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField F (Ω F)) [IsScalarTower K E (Ω F)]
    (X : SmoothProjCurve K) (J : SAV.AbVar K)
    (φ : (baseChangeOver K E).obj X.toOver ⟶ (baseChangeOver K E).obj J.sch)
    (η : spec K E ⟶ X.toOver) (q : spec K (Kbar K F) ⟶ X.toOver)
    (hconst : ∀ y₁ y₂ : spec K (Kbar K F) ⟶ X.toOver, ∃ t : J.Point (Kbar K F),
      abelValue J φ (IsScalarTower.toAlgHom K E (Ω F)) (specMap (Kbar K F).val ≫ y₁) -
        abelValue J φ (IsScalarTower.toAlgHom K E (Ω F)) (specMap (Kbar K F).val ≫ y₂) =
          J.map (Kbar K F).val t)
    (σ : Gal(Ω F / F)) (hσ : σ ∈ E.fixingSubgroup) :
    let a := genericAbelDifference X J φ (IsScalarTower.toAlgHom K E (Ω F)) η q
    ∃ t : J.Point (Kbar K F), J.map (σ.toAlgHom.restrictScalars K) a =
      a + J.map (Kbar K F).val t := by
  let ι := IsScalarTower.toAlgHom K E (Ω F)
  let f := σ.toAlgHom.restrictScalars K
  let g := (res K F σ).toAlgHom
  have hι : f.comp ι = ι :=
    AlgHom.ext fun x ↦ (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ x x.property
  have hκ : f.comp (Kbar K F).val = (Kbar K F).val.comp g :=
    AlgHom.ext fun x ↦ (res_apply_coe K F σ x).symm
  have hη : specMap f ≫ specMap ι ≫ η = specMap ι ≫ η := by
    rw [← Category.assoc, ← specMap_comp, hι]
  have hq : specMap f ≫ specMap (Kbar K F).val ≫ q =
      specMap (Kbar K F).val ≫ specMap g ≫ q := by
    rw [← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, hκ]
  obtain ⟨t, ht⟩ := hconst q (specMap g ≫ q)
  change abelValue J φ ι (specMap (Kbar K F).val ≫ q) -
    abelValue J φ ι (specMap (Kbar K F).val ≫ specMap g ≫ q) = _ at ht
  change ∃ t : J.Point (Kbar K F),
    J.map f (genericAbelDifference X J φ ι η q) =
      genericAbelDifference X J φ ι η q + J.map (Kbar K F).val t
  refine ⟨t, ?_⟩
  unfold genericAbelDifference
  rw [map_sub, map_abelValue J φ ι ι f hι, map_abelValue J φ ι ι f hι, hη, hq, ← ht]
  abel

end

end SectionConjecture
