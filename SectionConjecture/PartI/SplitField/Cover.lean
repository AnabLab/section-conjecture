import SectionConjecture.PartI.SplitField.Point
import SectionConjecture.PartI.LocalCoverDeck
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-! # The Abel cover under base change (draft §4) -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.SplitPieces

open LocalCover SmoothProjCurve AbelianVariety

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

local notation "bc" => baseChangeOver k K
local notation "𝒥K" => 𝒥.baseChange K
local notation "zK" => baseChangeLocalPoint K z

private abbrev coverCurveIso :
    (X.baseChangeCurve K).baseChange K ≅ (bc).obj (X.baseChange k) :=
  curveSelfIso (X := X.baseChangeCurve K) ≪≫ (bc).mapIso (curveSelfIso (X := X)).symm

private abbrev coverJacIso :
    (jac 𝒥K K).toOver ≅ (bc).obj (jac 𝒥 k).toOver :=
  jacSelfIso 𝒥K ≪≫ (bc).mapIso (jacSelfIso 𝒥).symm

private theorem insert_iso_inv {C : Type*} [Category C] {P Q R S T : C}
    (e : P ≅ Q) (f : P ⟶ R) (g : R ⟶ S) (h : S ⟶ T) :
    f ≫ g ≫ h = e.hom ≫ (e.inv ≫ f ≫ g) ≫ h := by simp

private theorem remove_iso_inv {C : Type*} [Category C] {P Q R S : C}
    (f : P ⟶ Q) (g : Q ⟶ R) (e : R ≅ S) :
    (f ≫ g ≫ e.hom) ≫ e.inv = f ≫ g := by simp

private theorem coverAbelComm :
    abelEmbedding 𝒥K zK ≫ (coverJacIso K 𝒥).hom =
      (coverCurveIso (X := X) K).hom ≫ (bc).map (abelEmbedding 𝒥 z) := by
  let c := curveSelfIso (X := X.baseChangeCurve K)
  let a := jacSelfIso 𝒥
  let b := jacSelfIso 𝒥K
  have h : (bc).map ((curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫ a.hom) =
      c.inv ≫ abelEmbedding 𝒥K zK ≫ b.hom := mapped_abelEmbedding K 𝒥 z
  change abelEmbedding 𝒥K zK ≫ b.hom ≫ (bc).map a.inv =
    (c.hom ≫ (bc).map (curveSelfIso (X := X)).inv) ≫ (bc).map (abelEmbedding 𝒥 z)
  calc
    _ = c.hom ≫ (c.inv ≫ abelEmbedding 𝒥K zK ≫ b.hom) ≫ (bc).map a.inv :=
      insert_iso_inv c (abelEmbedding 𝒥K zK) b.hom ((bc).map a.inv)
    _ = c.hom ≫ (bc).map
        ((curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z ≫ a.hom) ≫ (bc).map a.inv :=
      congrArg (fun f ↦ c.hom ≫ f ≫ (bc).map a.inv) h.symm
    _ = c.hom ≫ (bc).map ((curveSelfIso (X := X)).inv ≫ abelEmbedding 𝒥 z) := by
      exact congrArg (c.hom ≫ ·) (((bc).map_comp _ _).symm.trans <|
        congrArg (bc).map (remove_iso_inv (curveSelfIso (X := X)).inv (abelEmbedding 𝒥 z) a))
    _ = _ := by
      rw [Functor.map_comp, Category.assoc]

/-- The canonical identification of an abelian variety with its base change along the
identity preserves the group law. -/
theorem isMonHom_baseChangeSelf_hom (A : AbelianVariety k) :
    IsMonHom (baseChangeSelfIso A.toOver).hom := by
  apply isMonHom_of_one_hom (A := (A.baseChange k).toOver) (B := A.toOver)
  apply Over.OverMorphism.ext
  change η[(A.baseChange k).toOver].left ≫ SmoothProjCurve.baseChangeFst A k = η[A.toOver].left
  rw [unit_left_fst, spec_algebraMap_self, Category.id_comp]

private theorem comp_mulBy_nat {L : Type} [Field L] (A : AbelianVariety L)
    {Y : Over (Spec (.of L))} (a : Y ⟶ A.toOver) (N : ℕ) :
    a ≫ Hom.toOverHom (mulBy A N) = a ^ N := by
  rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast, LocalCover.toOverHom_pow,
    Hom.toOverHom_id, MonObj.comp_pow, Category.comp_id]

private theorem mulBy_nat_naturality {L : Type} [Field L] (A B : AbelianVariety L)
    (a : A.toOver ⟶ B.toOver) [IsMonHom a] (N : ℕ) :
    Hom.toOverHom (mulBy A N) ≫ a = a ≫ Hom.toOverHom (mulBy B N) :=
  calc
    _ = ((𝟙 A.toOver) ^ N) ≫ a := congrArg (· ≫ a)
      ((Category.id_comp _).symm.trans (comp_mulBy_nat A (𝟙 _) N))
    _ = a ^ N := (MonObj.pow_comp _ _ a).trans (congrArg (· ^ N) (Category.id_comp a))
    _ = _ := (comp_mulBy_nat B a N).symm

private theorem coverMulComm (N : ℕ) :
    mulMap 𝒥K K N ≫ (coverJacIso K 𝒥).hom =
      (coverJacIso K 𝒥).hom ≫ (bc).map (mulMap 𝒥 k N) := by
  let a := jacSelfIso 𝒥
  let b : (jac 𝒥K K).toOver ⟶ (𝒥.J.baseChange K).toOver := (jacSelfIso 𝒥K).hom
  have : IsMonHom a.hom := isMonHom_baseChangeSelf_hom 𝒥.J
  have : IsMonHom a.inv := inferInstance
  have : IsMonHom b := isMonHom_baseChangeSelf_hom (𝒥K).J
  let q : (𝒥.J.baseChange K).toOver ⟶ ((jac 𝒥 k).baseChange K).toOver := (bc).map a.inv
  have : IsMonHom q := Functor.map.instIsMonHom (F := bc) (X := _) (Y := _) (f := a.inv)
  let f : (jac 𝒥K K).toOver ⟶ ((jac 𝒥 k).baseChange K).toOver := b ≫ q
  have : IsMonHom f := instIsMonHomComp b q
  have hm : (bc).map (mulMap 𝒥 k N) =
      Hom.toOverHom (mulBy ((jac 𝒥 k).baseChange K) N) := by
    rw [← AbelianVariety.baseChange_mulBy]
    exact (toBCHom_baseChange _).symm
  exact (mulBy_nat_naturality _ _ f N).trans (congrArg (f ≫ ·) hm.symm)

/-- Pullbacks of multiplication by `N` along the Abel embedding commute with field extension
(draft §4, splitlocal.tex l.99–117). -/
def coverBaseChangeIso (N : ℕ) :
    cover 𝒥K zK N ≅ (bc).obj (cover 𝒥 z N) :=
  let e₁ := coverCurveIso (X := X) K
  let e₂ := coverJacIso K 𝒥
  let m := pullback.map (abelEmbedding 𝒥K zK) (mulMap 𝒥K K N)
    ((bc).map (abelEmbedding 𝒥 z)) ((bc).map (mulMap 𝒥 k N))
    e₁.hom e₂.hom e₂.hom (coverAbelComm K 𝒥 z) (coverMulComm K 𝒥 N)
  let hm : IsIso m := pullback.map_isIso _ _ _ _ e₁.hom e₂.hom e₂.hom _ _
  let e := @asIso _ _ _ _ m hm
  e ≪≫ (PreservesPullback.iso bc (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)).symm

/-- The comparison of covers commutes with the projection to the curve. -/
@[reassoc]
theorem coverBaseChangeIso_hom_toCurve (N : ℕ) :
    (coverBaseChangeIso K 𝒥 z N).hom ≫ (bc).map (toCurve 𝒥 z N) =
      toCurve 𝒥K zK N ≫ (curveSelfIso (X := X.baseChangeCurve K)).hom ≫
        (bc).map (curveSelfIso (X := X)).inv := by
  change (_ ≫ (PreservesPullback.iso bc (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)).inv) ≫
    (bc).map (pullback.fst (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)) = _
  rw [Category.assoc, PreservesPullback.iso_inv_fst]
  exact pullback.lift_fst _ _ _

/-- The comparison of covers commutes with the projection to the Jacobian. -/
@[reassoc]
theorem coverBaseChangeIso_hom_toJac (N : ℕ) :
    (coverBaseChangeIso K 𝒥 z N).hom ≫ (bc).map (toJac 𝒥 z N) =
      toJac 𝒥K zK N ≫ (jacSelfIso 𝒥K).hom ≫ (bc).map (jacSelfIso 𝒥).inv := by
  change (_ ≫ (PreservesPullback.iso bc (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)).inv) ≫
    (bc).map (pullback.snd (abelEmbedding 𝒥 z) (mulMap 𝒥 k N)) = _
  rw [Category.assoc, PreservesPullback.iso_inv_snd]
  exact pullback.lift_snd _ _ _

end SectionConjecture.SplitPieces
