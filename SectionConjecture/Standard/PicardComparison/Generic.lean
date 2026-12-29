import SectionConjecture.Standard.PicardComparison.Tower
import SectionConjecture.Foundations.DeckAction

/-!
# One generic comparison for every extension

Step 5 of #2313 (Lemma 4.1). Choose the isomorphism at the section over the
ground field. The Abel–Jacobi system, including its compatibility with extension
of scalars, then identifies the Picard action over every extension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.PicardComparison

open SmoothProjCurve
open JacobianExistence (abelFamily)

variable {S : Scheme.{0}} {Z : SFT S} {s : SFT.base S ⟶ Z} {J : AGp S}
  {P : RelPic.Lines Z (RelPic.over J.alg)}
  {K : Type} [Field K] {X : SmoothProjCurve K} {i : Sp K ⟶ S}
  (𝒥 : X.AbelJacobiSystem) (L : Type) [Field L] [Algebra K L]

local notation "l" => Sp.map (algebraMap K L)

/-- Take the comparison over `K` to the field `L`. -/
def extendIso {A : Over (Sp K)} (e : A ≅ (Over.pullback i).obj J.over) :
    (Over.pullback l).obj A ≅ (Over.pullback (l ≫ i)).obj J.over :=
  (Over.pullback l).mapIso e ≪≫ tower rfl J.over

instance {A : Over (Sp K)} [MonObj A] (e : A ≅ (Over.pullback i).obj J.over)
    [IsMonHom e.hom] : IsMonHom (extendIso L e).hom := by
  unfold extendIso
  rw [Iso.trans_hom, Functor.mapIso_hom]
  infer_instance

variable (x : PicCore.star K ⟶ X.toSFT)

private abbrev groundPoint : 𝟙_ (Over (Sp K)) ⟶ X.toOver := Over.homMk x.hom x.over

private abbrev selfPoint : X.Point K :=
  groundPoint x ≫ (baseChangeSelfIso X.toOver).inv

private abbrev groundAbel : X.toOver ⟶ 𝒥.J.toOver :=
  (baseChangeSelfIso X.toOver).inv ≫ 𝒥.abelJacobi K (selfPoint x) ≫
    (baseChangeSelfIso 𝒥.J.toOver).hom

private abbrev extended : X.Point L := extendPoint (Algebra.ofId K L) (selfPoint x)

private theorem extended_fst : (extended L x).left ≫ bcFst L X.toOver = l ≫ x.hom := by
  rw [← baseChangeProj_bcFst X.toOver (Algebra.ofId K L), ← Category.assoc,
    extended, extendPoint_left_baseChangeProj, Category.assoc]
  change _ ≫ (selfPoint x).left ≫ (baseChangeSelfIso X.toOver).hom.left = _
  rw [← Over.comp_left, selfPoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem extended_abel :
    (𝒥.abelJacobi L (extended L x)).left ≫ bcFst L 𝒥.J.toOver =
      bcFst L X.toOver ≫ (groundAbel 𝒥 x).left := by
  have h := 𝒥.abelJacobi_baseChange K L (Algebra.ofId K L) (selfPoint x)
    (extended L x) (extendPoint_left_baseChangeProj _ _)
  have hproj : bcFst L X.toOver ≫ (baseChangeSelfIso X.toOver).inv.left =
      baseChangeProj X.toOver (Algebra.ofId K L) := by
    rw [← baseChangeProj_bcFst X.toOver (Algebra.ofId K L)]
    change (baseChangeProj X.toOver (Algebra.ofId K L) ≫
      (baseChangeSelfIso X.toOver).hom.left) ≫ _ = _
    rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]
  rw [groundAbel, Over.comp_left, ← Category.assoc, hproj]
  exact h.symm

private theorem extend_comp {A : Over (Sp K)} {b : X.toOver ⟶ A}
    {b' : X.baseChange L ⟶ (Over.pullback l).obj A}
    (hb : b'.left ≫ bcFst L A = bcFst L X.toOver ≫ b.left)
    (e : A ≅ (Over.pullback i).obj J.over) :
    (b' ≫ (extendIso L e).hom).left ≫ pullback.fst J.over.hom (l ≫ i) =
      bcFst L X.toOver ≫ (b ≫ e.hom).left ≫ pullback.fst J.over.hom i := by
  simp only [extendIso, Iso.trans_hom, Functor.mapIso_hom, Over.comp_left, Category.assoc,
    tower_fst]
  have hm : ((Over.pullback l).map e.hom).left ≫
      pullback.fst (pullback.snd J.over.hom i) l = bcFst L A ≫ e.hom.left := bcFst_map _
  rw [← Category.assoc ((Over.pullback l).map e.hom).left, hm]
  change b'.left ≫ (bcFst L A ≫ e.hom.left) ≫ pullback.fst J.over.hom i =
    bcFst L X.toOver ≫ b.left ≫ e.hom.left ≫ pullback.fst J.over.hom i
  erw [Category.assoc, ← Category.assoc, hb, Category.assoc]

private theorem dim_one [IsIntegral X.toOver.left] (z : X.toSFT.X) :
    X.toSFT.π.rdim z = 1 := by
  exact_mod_cast (X.toOver.hom.rdim_eq_dim z).trans X.dim_eq_one

/-- The automorphism of the extended curve as a morphism of finite type schemes. -/
def curveAut (τ : Aut (X.baseChange L)) : X.sftBaseChange L ≅ X.sftBaseChange L where
  hom := ⟨τ.hom.left, τ.hom.w⟩
  inv := ⟨τ.inv.left, τ.inv.w⟩
  hom_inv_id := SFT.Hom.ext (congrArg Over.Hom.left τ.hom_inv_id)
  inv_hom_id := SFT.Hom.ext (congrArg Over.Hom.left τ.inv_hom_id)

/-- The section over the ground field, considered over the extension. -/
abbrev pointOver : PicCore.star L ⟶ X.sftBaseChange L :=
  ⟨(extended L x).left, (extended L x).w⟩

variable (r : RelPic.RepresentsZero Z s J P) (c : SFT.Cart i X.toSFT Z)
  (hx : x.hom ≫ c.hom = i ≫ s.hom)

include hx in
theorem pointOver_comp :
    (pointOver L x).hom ≫ ((X.toSFT.cart l).comp c).hom = (l ≫ i) ≫ s.hom := by
  change (extended L x).left ≫ bcFst L X.toOver ≫ c.hom = _
  rw [← Category.assoc, extended_fst, Category.assoc, hx, Category.assoc]

open AbelianVariety.Hom (toOverHom)

private theorem translate (y : X.Point L) (τ : Aut (X.baseChange L)) :
    𝒥.abelJacobi L (extended L x) ≫ toOverHom (AbelianVariety.End.toHom (𝒥.autAction L y τ)) =
      (τ.hom ≫ 𝒥.abelJacobi L (extended L x)) /
        (toUnit _ ≫ extended L x ≫ τ.hom ≫ 𝒥.abelJacobi L (extended L x)) := by
  rw [𝒥.autAction_eq L y (extended L x), 𝒥.autAction_apply, AbelJacobiSystem.abelJacobi_pushforwardAt,
    𝒥.abelJacobi_translate L (extended L x) (extended L x ≫ τ.hom), GrpObj.comp_div]
  simp only [comp_toUnit_assoc, Category.assoc]

set_option maxHeartbeats 400000 in
include r hx in
/-- Choose a single comparison over the ground field. After scalar extension it takes
the normalized pullback by the inverse automorphism to the Jacobian action. -/
theorem exists_generic [Smooth J.alg.π] [IsProper J.alg.π] [GeometricallyConnected J.alg.π] :
    ∃ e : 𝒥.J.toOver ≅ (Over.pullback i).obj J.over, IsMonHom e.hom ∧
      ∀ (L : Type) [Field L] [Algebra K L] (y : X.Point L) (τ : Aut (X.baseChange L))
        (b : End ((Over.pullback (Sp.map (algebraMap K L) ≫ i)).obj J.over)),
        let Q := fibreLine ((X.toSFT.cart (Sp.map (algebraMap K L))).comp c) J P
        PicCore.specializeLine _ b Q = PicCore.normalize (pointOver L x)
          (PicCore.restrictLine (curveAut L τ).inv Q) →
        b = (extendIso L e).inv ≫ toOverHom (AbelianVariety.End.toHom (𝒥.autAction L y τ)) ≫
          (extendIso L e).hom := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨e, he, h⟩ := exists_iso_fibre r c hx (dim_one (X := X))
    (B := 𝒥.J) (j := groundAbel 𝒥 x) (X.isAlbanese_ground 𝒥 (groundPoint x))
  refine ⟨e, he, ?_⟩
  intro L _ _ y τ b Q hb
  let a := X.toSFT.cart (Sp.map (algebraMap K L))
  let z := pointOver L x
  have hz := pointOver_comp L x c hx
  let j := 𝒥.abelJacobi L (extended L x)
  let e' := extendIso L e
  have hm : IsMonHom e'.hom := inferInstanceAs (IsMonHom (extendIso L e).hom)
  have hj : PicCore.specializeLine _ (j ≫ e'.hom) Q = abelFamily _ z :=
    baseLine_abel c (J.alg.cart i) (a.comp c) (J.alg.cart _) a rfl
      (x := x) (y := z) (extended_fst L x) (dim_one (X := X)) (X.rdim_sftBaseChange L)
      (b := groundAbel 𝒥 x ≫ e.hom) (b' := j ≫ e'.hom)
      (extend_comp L (X := X) (b := groundAbel 𝒥 x) (b' := j) (extended_abel 𝒥 L x) e) h
  have hφ := action_fibre r (a.comp c) hz (X.rdim_sftBaseChange L)
    (B := 𝒥.J.baseChange L) (j := j) (𝒥.isAlbanese L (extended L x)) e' (hmon := hm) hj
    (curveAut L τ)
    (AbelianVariety.End.toHom (𝒥.autAction L y τ)) (translate 𝒥 L x y τ)
  exact hom_ext (NormalModel.representsZero_pullback r (a.comp c) hz) (hb.trans hφ.symm)

end SectionConjecture.PicardComparison
