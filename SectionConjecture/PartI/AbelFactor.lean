import SectionConjecture.PartI.GenericAbel
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange

/-!
# Factorization of pointed Abel values

Use the Albanese property over the function field and compare points under base change.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory SAV
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

variable {K E L : Type} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]

private def specTowerIso :
    spec K L ≅ (Over.map (spec K E).hom).obj (spec E L) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((spec E L).hom ≫ (spec K E).hom) = (spec K L).hom
    rw [Category.id_comp]
    exact (specMap (IsScalarTower.toAlgHom K E L)).w)

private def precomposeIsoMulEquiv {S : Scheme.{0}} {U V Z : Over S} [GrpObj Z]
    (e : U ≅ V) : (V ⟶ Z) ≃* (U ⟶ Z) where
  toFun x := e.hom ≫ x
  invFun x := e.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := MonObj.comp_mul _ _ _

/-- View the points of the abelian variety over `K` as points of its base change to `E`. -/
def baseChangeAbVarPointEquiv (J : AbelianVariety K) :
    (ofTC J).Point L ≃+ (ofTC (J.baseChange E)).Point L :=
  ((TauCeti.GroupScheme.baseChangePointMulEquiv (spec K E).hom (Grp.mk J.toOver)
    (spec E L)).trans
      (precomposeIsoMulEquiv (specTowerIso (K := K) (E := E) (L := L)))).symm.toAdditive

private theorem baseChangeAbVarPointEquiv_symm_apply_left (J : AbelianVariety K)
    (x : (ofTC (J.baseChange E)).Point L) :
    (Additive.toMul ((baseChangeAbVarPointEquiv J).symm x)).left =
      (Additive.toMul x).left ≫ pullback.fst J.toOver.hom (spec K E).hom := by
  change 𝟙 (Spec (.of L)) ≫ ((Additive.toMul x).left ≫
    pullback.fst J.toOver.hom (spec K E).hom) = _
  rw [Category.id_comp]

/-- A point of a `K`-scheme over `L` can be evaluated on the base change to `E`
using the specified scalar tower. -/
def pointOfScalarTower {Y : Over (Spec (.of K))} (y : spec K L ⟶ Y) :
    spec E L ⟶ (baseChangeOver K E).obj Y :=
  Over.homMk (baseChangePoint (IsScalarTower.toAlgHom K E L) y) (pullback.lift_snd _ _ _)

/-- Evaluate an `E`-morphism at an `L`-point of the original curve, as a point of
the abelian variety over `E`. -/
def relativeAbelValue (A : SAV.AbVar E) {Y : Over (Spec (.of K))}
    (ψ : (baseChangeOver K E).obj Y ⟶ A.sch) (y : spec K L ⟶ Y) : A.Point L :=
  Additive.ofMul (pointOfScalarTower y ≫ ψ)

private theorem baseChangeAbVarPointEquiv_abelValue (J : AbelianVariety K)
    {Y : Over (Spec (.of K))} (φ : (baseChangeOver K E).obj Y ⟶ (J.baseChange E).toOver)
    (y : spec K L ⟶ Y) :
    baseChangeAbVarPointEquiv J (abelValue (ofTC J) φ (IsScalarTower.toAlgHom K E L) y) =
      relativeAbelValue (ofTC (J.baseChange E)) φ y := by
  apply (baseChangeAbVarPointEquiv J).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [baseChangeAbVarPointEquiv_symm_apply_left]
  change baseChangePoint (IsScalarTower.toAlgHom K E L) y ≫ φ.left ≫ _ =
    (baseChangePoint (IsScalarTower.toAlgHom K E L) y ≫ φ.left) ≫ _
  exact (Category.assoc _ _ _).symm

private theorem baseChangeAbVarPointEquiv_map (J : AbelianVariety K)
    (f : L →ₐ[E] L) (x : (ofTC J).Point L) :
    baseChangeAbVarPointEquiv (E := E) J ((ofTC J).map (f.restrictScalars K) x) =
      (ofTC (J.baseChange E)).map f (baseChangeAbVarPointEquiv J x) := by
  let e := baseChangeAbVarPointEquiv (E := E) (L := L) J
  let v := e x
  have hv : (Additive.toMul v).left ≫ pullback.fst J.toOver.hom (spec K E).hom =
      (Additive.toMul x).left := by
    refine (baseChangeAbVarPointEquiv_symm_apply_left J v).symm.trans ?_
    exact congrArg (fun z : (ofTC J).Point L ↦ (Additive.toMul z).left) (e.symm_apply_apply x)
  apply e.symm.injective
  change e.symm (e ((ofTC J).map (f.restrictScalars K) x)) =
    e.symm ((ofTC (J.baseChange E)).map f v)
  rw [e.symm_apply_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (specMap (f.restrictScalars K)).left ≫ (Additive.toMul x).left =
    (Additive.toMul ((baseChangeAbVarPointEquiv J).symm
      ((ofTC (J.baseChange E)).map f v))).left
  refine Eq.trans ?_ (baseChangeAbVarPointEquiv_symm_apply_left J
    ((ofTC (J.baseChange E)).map f v)).symm
  exact (congrArg (fun z : Spec (.of L) ⟶ J.toOver.left ↦ (specMap f).left ≫ z) hv.symm).trans
    (Category.assoc _ _ _).symm

private def abelianVarietyPointHom {J A : AbelianVariety E} (f : J ⟶ A) :
    (ofTC J).Point L →+ (ofTC A).Point L :=
  (TauCeti.GroupScheme.pointMap
    (G := Grp.mk J.toOver) (H := Grp.mk A.toOver) f.hom.hom (spec E L)).toAdditive

private theorem abelianVarietyPointHom_relativeAbelValue {J A : AbelianVariety E}
    {Y : Over (Spec (.of K))} (φ : (baseChangeOver K E).obj Y ⟶ J.toOver)
    (u : J ⟶ A) (y : spec K L ⟶ Y) :
    abelianVarietyPointHom u (relativeAbelValue (ofTC J) φ y) =
      relativeAbelValue (ofTC A) (φ ≫ AbelianVariety.Hom.toOverHom u) y := by
  apply Additive.toMul.injective
  change (pointOfScalarTower y ≫ φ) ≫ AbelianVariety.Hom.toOverHom u =
    pointOfScalarTower y ≫ φ ≫ AbelianVariety.Hom.toOverHom u
  exact Category.assoc _ _ _

private theorem abelianVarietyPointHom_map {J A : AbelianVariety E} (u : J ⟶ A)
    (f : L →ₐ[E] L) (x : (ofTC J).Point L) :
    abelianVarietyPointHom u ((ofTC J).map f x) =
      (ofTC A).map f (abelianVarietyPointHom u x) := by
  apply Additive.toMul.injective
  let a : spec E L ⟶ J.toOver := Additive.toMul x
  change (specMap f ≫ a) ≫ AbelianVariety.Hom.toOverHom u =
    specMap f ≫ a ≫ AbelianVariety.Hom.toOverHom u
  exact Category.assoc _ _ _

set_option maxHeartbeats 400000 in
/-- A morphism over `E` taking the specified point to the origin factors through the
Abel map over `E`, also on `L`-points. The induced map on the original Jacobian points
commutes with coefficient maps over `E`. -/
theorem JacobianData.exists_abelValue_factor {X : SmoothProjCurve K}
    (jd : JacobianData K X) (ξ : spec K E ⟶ X.toOver) (A : SAV.AbVar E)
    (ψ : X.baseChange E ⟶ A.sch)
    (hψ : X.rationalPointOfSpec ξ ≫ ψ = MonObj.one (X := A.sch)) :
    ∃ h : (ofTC jd.J).Point L →+ A.Point L,
      (∀ y : spec K L ⟶ X.toOver,
        h (abelValue (ofTC jd.J) (jd.genericAbel ξ) (IsScalarTower.toAlgHom K E L) y) =
          relativeAbelValue A ψ y) ∧
      ∀ (f : L →ₐ[E] L) x, h ((ofTC jd.J).map (f.restrictScalars K) x) = A.map f (h x) := by
  let J := jd.J.baseChange E
  let φ : X.baseChange E ⟶ J.toOver := jd.genericAbel ξ
  have hφ : AbelianVariety.IsAlbanese (X.rationalPointOfSpec ξ) φ :=
    jd.isAlbanese E (X.rationalPointOfSpec ξ)
  obtain ⟨u, hu, _⟩ := hφ.existsUnique_fac A.toTC ψ hψ
  let h : (ofTC J).Point L →+ A.Point L := abelianVarietyPointHom (L := L) u
  let e : (ofTC jd.J).Point L ≃+ (ofTC J).Point L := baseChangeAbVarPointEquiv jd.J
  refine ⟨h.comp e.toAddMonoidHom, ?_, ?_⟩
  · intro y
    have h₁ : e (abelValue (ofTC jd.J) φ (IsScalarTower.toAlgHom K E L) y) =
        relativeAbelValue (ofTC J) φ y := baseChangeAbVarPointEquiv_abelValue jd.J φ y
    have h₂ : h (relativeAbelValue (ofTC J) φ y) =
        relativeAbelValue A ψ y := by
      refine (abelianVarietyPointHom_relativeAbelValue φ u y).trans ?_
      exact congrArg (fun z : X.baseChange E ⟶ A.sch ↦ relativeAbelValue A z y) hu
    exact (congrArg h h₁).trans h₂
  · intro f x
    have h₁ : e ((ofTC jd.J).map (f.restrictScalars K) x) = (ofTC J).map f (e x) :=
      baseChangeAbVarPointEquiv_map jd.J f x
    have h₂ : h ((ofTC J).map f (e x)) = A.map f (h (e x)) :=
      abelianVarietyPointHom_map u f (e x)
    exact (congrArg h h₁).trans h₂

end

end SectionConjecture
