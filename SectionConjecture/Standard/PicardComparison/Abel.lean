import SectionConjecture.Standard.CompactTypeAction
import SectionConjecture.Standard.PicardComparison.Normalization
import SectionConjecture.Standard.RelativePicZero
import SectionConjecture.Foundations.DeckAction
import SectionConjecture.Standard.ReducedCurvePicZero

/-!
# Automorphisms and the pointed Abel family

The identification of the two generic-fibre actions in step 5 of #2313 (Lemma 4.1)
comes from the invariance of the diagonal under simultaneous change of coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.PicardComparison

open ReducedCurve (normalize_restrictLine_normalize)
open JacobianExistence (abelFamily)

variable {k : Type} [Field k] {Y : SchFT k} {x : star k ⟶ Y}
  {D : AGp (Sp k)} {P : Lines Y (PicCore.over D.alg)}

private theorem specialize_mul (r : RepresentsZero Y x D P) {T : Over (Sp k)}
    (f g : T ⟶ D.over) :
    specializeLine Y (f * g) P = specializeLine Y f P + specializeLine Y g P := by
  let h : T ⟶ PicCore.over (D.prod D).alg := lift f g
  have hf : h ≫ PicCore.toOver (SFT.fst D.alg D.alg) = f := lift_fst f g
  have hg : h ≫ PicCore.toOver (SFT.snd D.alg D.alg) = g := lift_snd f g
  change specializeLine Y (h ≫ PicCore.toOver D.addHom) P = _
  rw [← specializeLine_specializeLine, r.add, map_add, specializeLine_specializeLine,
    specializeLine_specializeLine, hf, hg]
  rfl

/-- The group law on the representing object gives subtraction of families. -/
theorem specialize_div (r : RepresentsZero Y x D P) {T : Over (Sp k)}
    (f g : T ⟶ D.over) :
    specializeLine Y (f / g) P = specializeLine Y f P - specializeLine Y g P :=
  eq_sub_iff_add_eq.mpr (by rw [← specialize_mul r, div_mul_cancel])

private theorem diagonal [Smooth Y.π] (hd : ∀ z, Y.π.rdim z = 1) (f : Y ≅ Y) :
    let F : Lines Y (PicCore.over Y) := Scheme.pic _ (Y.π.cut_diagonal hd).choose
    restrictLine f.inv F = specializeLine Y (PicCore.toOver f.hom) F := by
  intro F
  let c : SFT.Cart (𝟙 (Sp k)) Y Y :=
    ⟨f.hom.hom, IsPullback.of_horiz_isIso ⟨f.hom.over.trans (Category.comp_id _).symm⟩⟩
  obtain ⟨hF, hσ, hΔ⟩ := (Y.π.cut_diagonal hd).choose_spec.choose_spec
  have hpic : (RelPic.pairMap c).picMap F = F :=
    (pic_eq_of_isHypersurface hF (hF.pull _) hσ hΔ
      (hΔ.pull (RelPic.isPullback_diagonal c))).symm
  have h : restrictObj f.inv (PicCore.over Y) ≫ RelPic.pairMap c =
      changeParam Y (PicCore.toOver f.hom) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, RelPic.pairMap_fst, restrictObj_fst_assoc, changeParam_fst]
      change _ ≫ f.inv.hom ≫ f.hom.hom = _
      rw [← SFT.comp_hom, f.inv_hom_id, SFT.id_hom, Category.comp_id]
    · rw [Category.assoc, RelPic.pairMap_snd, restrictObj_snd_assoc, changeParam_snd]
      rfl
  calc
    _ = restrictLine f.inv ((RelPic.pairMap c).picMap F) := by rw [hpic]
    _ = _ := by rw [restrictLine, Scheme.Hom.picMap_picMap, h]; rfl

/-- Pullback along the inverse automorphism on the curve acts on the Abel family as
pullback along the automorphism on the parameter, followed by subtraction at `x`. -/
theorem abelFamily_action [Smooth Y.π] (hd : ∀ z, Y.π.rdim z = 1) (f : Y ≅ Y) :
    PicCore.normalize x (restrictLine f.inv (abelFamily Y x)) =
      specializeLine Y (PicCore.toOver f.hom) (abelFamily Y x) -
        specializeLine Y (PicCore.toOver (Y.toBase ≫ x))
          (specializeLine Y (PicCore.toOver f.hom) (abelFamily Y x)) := by
  let a := PicCore.toOver f.hom
  let z := PicCore.toOver (Y.toBase ≫ x)
  let F : Lines Y (PicCore.over Y) := Scheme.pic _ (Y.π.cut_diagonal hd).choose
  have hF : abelFamily Y x = PicCore.normalize x (F - specializeLine Y z F) := by
    rw [abelFamily, dite_eq_left (show Smooth Y.π ∧ ∀ z, Y.π.rdim z = 1 from ⟨inferInstance, hd⟩)]
  have hf : restrictLine f.inv F = specializeLine Y a F := diagonal hd f
  have haz : a ≫ z = z := by
    change PicCore.toOver (f.hom ≫ Y.toBase ≫ x) = _
    rw [← Category.assoc, show f.hom ≫ Y.toBase = Y.toBase from Subsingleton.elim _ _]
  change _ = specializeLine Y a _ - specializeLine Y z (specializeLine Y a _)
  rw [hF, normalize_restrictLine_normalize, map_sub, ← specialize_restrict, hf,
    specialize_normalize, specialize_normalize, ← map_sub, map_sub (specializeLine Y a),
    specializeLine_specializeLine a z,
    haz, map_sub (specializeLine Y z), specializeLine_specializeLine z z, show z ≫ z = z from ?_]
  · congr 1
    abel
  · change PicCore.toOver ((Y.toBase ≫ x) ≫ Y.toBase ≫ x) = _
    rw [← Category.assoc, show (Y.toBase ≫ x) ≫ Y.toBase = Y.toBase from Subsingleton.elim _ _]

open TauCeti.AlgebraicGeometry
open AbelianVariety (IsAlbanese)
open AbelianVariety.Hom (toOverHom)

private theorem ext_albanese {B : Over (Sp k)} {J : AbelianVariety k}
    {q : 𝟙_ _ ⟶ B} {j : B ⟶ J.toOver} (hj : IsAlbanese q j)
    (φ : J ⟶ J) (g : J.toOver ⟶ J.toOver) [IsMonHom g]
    (h : j ≫ toOverHom φ = j ≫ g) : toOverHom φ = g := by
  let ψ := AbelianVariety.Hom.mk' g (IsMonHom.one_hom g) (IsMonHom.mul_hom g)
  have hψ : toOverHom ψ = g := AbelianVariety.Hom.toOverHom_mk' ..
  rw [← hψ] at h ⊢
  exact congrArg toOverHom (hj.hom_ext h)

/-- The Albanese action on the Jacobian corresponds to normalized pullback on the
Picard representative, provided the identification takes the pointed Albanese map to
the classifying map of the Abel family. -/
theorem specialize_action [Smooth Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    (r : RepresentsZero Y x D P) {J : AbelianVariety k}
    {j : PicCore.over Y ⟶ J.toOver}
    (hj : IsAlbanese (Over.homMk x.hom x.over : 𝟙_ (Over (Sp k)) ⟶ PicCore.over Y) j)
    (e : J.toOver ≅ D.over) [IsMonHom e.hom]
    (he : specializeLine Y (j ≫ e.hom) P = abelFamily Y x)
    (f : Y ≅ Y) (φ : J ⟶ J)
    (hφ : j ≫ toOverHom φ = (PicCore.toOver f.hom ≫ j) /
      (PicCore.toOver (Y.toBase ≫ x) ≫ PicCore.toOver f.hom ≫ j)) :
    specializeLine Y (e.inv ≫ toOverHom φ ≫ e.hom) P =
      PicCore.normalize x (restrictLine f.inv P) := by
  obtain ⟨a, ha⟩ := SmoothProjCurve.exists_classifying r f.inv
  have ha' : specializeLine Y a.asOver P = PicCore.normalize x (restrictLine f.inv P) := ha
  have h : toOverHom φ = e.hom ≫ a.asOver ≫ e.inv := by
    apply ext_albanese hj
    rw [← cancel_mono e.hom, hφ, GrpObj.div_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply hom_ext r
    let m := PicCore.toOver f.hom
    let z := PicCore.toOver (Y.toBase ≫ x)
    refine (specialize_div r (m ≫ j ≫ e.hom) (z ≫ m ≫ j ≫ e.hom)).trans ?_
    have h₁ : specializeLine Y (m ≫ j ≫ e.hom) P = specializeLine Y m (abelFamily Y x) :=
      (specializeLine_specializeLine m (j ≫ e.hom) P).symm.trans (congrArg _ he)
    have h₂ : specializeLine Y (z ≫ m ≫ j ≫ e.hom) P =
        specializeLine Y z (specializeLine Y m (abelFamily Y x)) :=
      (specializeLine_specializeLine z (m ≫ j ≫ e.hom) P).symm.trans (congrArg _ h₁)
    refine (congrArg₂ (· - ·) h₁ h₂).trans ((abelFamily_action hd f).symm.trans ?_)
    symm
    rw [← Category.assoc]
    refine (specializeLine_specializeLine (j ≫ e.hom) a.asOver P).symm.trans ?_
    rw [ha']
    exact (specialize_normalize x (j ≫ e.hom) _).trans (congrArg (PicCore.normalize x)
      ((specialize_restrict ..).trans (congrArg (restrictLine f.inv) he)))
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]
  exact ha'

end SectionConjecture.PicardComparison
