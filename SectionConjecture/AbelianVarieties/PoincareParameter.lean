import SectionConjecture.AbelianVarieties.PoincareSheaf
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid

/-!
# Parameters of algebraically trivial families

Transpose a family of line bundles on `T × A` and normalize along zero. For a family
algebraically trivial on each geometric fibre, the universal property of the dual gives a
parameter in `D(T)`. Normalization only changes the class by a pullback from `T`, so this
parameter represents the original section of the homogeneous Picard sheaf.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction
open OAI.AlgebraicGeometry.FunctionFieldBSD

open OAI.AlgebraicGeometry.FormalGeometry.Completion.RelativePicard.Construction

namespace SectionConjecture.AV.Bridge

section Sheaf

universe u

variable {S : Scheme.{u}} (A : Over S) [GrpObj A] (T : Over S)

/-- Sections of the homogeneous Picard sheaf embed into relative Picard sections. -/
theorem homogeneousPicardSheafInclusion_injective :
    Function.Injective
      ((UnbundledPicard.homogeneousPicardSheafInclusion A).hom.app (.op T)) := by
  have hm : Mono (UnbundledPicard.homogeneousPicardInclusion A) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro U
    exact (CategoryTheory.mono_iff_injective _).mpr Subtype.val_injective
  have hs : Mono (UnbundledPicard.homogeneousPicardSheafInclusion A) :=
    (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map_mono
      (UnbundledPicard.homogeneousPicardInclusion A)
  have hp : Mono (UnbundledPicard.homogeneousPicardSheafInclusion A).hom :=
    (sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map_mono
      (UnbundledPicard.homogeneousPicardSheafInclusion A)
  exact CategoryTheory.injective_of_mono
    ((UnbundledPicard.homogeneousPicardSheafInclusion A).hom.app (.op T))

/-- Forgetting homogeneity after sheafification gives the relative Picard class. -/
theorem homogeneousPicardSheafInclusion_toSheafify
    (q : (UnbundledPicard.homogeneousPicardPresheaf A).obj (.op T)) :
    (UnbundledPicard.homogeneousPicardSheafInclusion A).hom.app (.op T)
        ((toSheafify (Scheme.fppfTopology.over S)
          (UnbundledPicard.homogeneousPicardPresheaf A)).app (.op T) q) =
      (PicardSheaf.toRelativePicard A).app (.op T) q.val :=
  (ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) => X)
    (NatTrans.congr_app
      (toSheafify_naturality (Scheme.fppfTopology.over S)
        (UnbundledPicard.homogeneousPicardInclusion A)) (.op T)) q).symm

end Sheaf

variable {k : Type} [Field k] {A D : AGp (Sp k)}

/-- The swap `T × A ⟶ A × T`. -/
noncomputable def tensorSwap (A : AGp (Sp k)) (T : Over (Sp k)) :
    (T ⊗ A.over).left ⟶ Limits.pullback A.alg.π T.hom :=
  Limits.pullback.lift (f := A.alg.π) (g := T.hom)
    (snd T A.over).left (fst T A.over).left
    ((Over.w (snd T A.over)).trans (Over.w (fst T A.over)).symm)

/-- The first coordinate after swapping is the projection to the abelian variety. -/
theorem tensorSwap_fst (A : AGp (Sp k)) (T : Over (Sp k)) :
    tensorSwap A T ≫ Limits.pullback.fst A.alg.π T.hom = (snd T A.over).left :=
  Limits.pullback.lift_fst _ _ _

/-- The second coordinate after swapping is the projection to the parameter scheme. -/
theorem tensorSwap_snd (A : AGp (Sp k)) (T : Over (Sp k)) :
    tensorSwap A T ≫ Limits.pullback.snd A.alg.π T.hom = (fst T A.over).left :=
  Limits.pullback.lift_snd _ _ _

/-- The swap turns `1 × d` into `d × 1`. -/
theorem tensorSwap_comp_changeParam {T : Over (Sp k)} (d : T ⟶ D.over) :
    tensorSwap A T ≫ PicCore.changeParam A.alg (U := PicCore.over D.alg) d =
      (lift (fst T A.over ≫ d) (snd T A.over)).left ≫ swapMap A D := by
  refine Eq.trans ?_ (lift_left_comp_swapMap (fst T A.over ≫ d) (snd T A.over)).symm
  apply Limits.pullback.hom_ext (f := A.alg.π) (g := D.alg.π)
  · exact (Category.assoc _ _ _).trans
      (((congrArg (fun x => tensorSwap A T ≫ x)
        (PicCore.changeParam_fst (U := PicCore.over D.alg) A.alg d)).trans
          (tensorSwap_fst A T)).trans (Limits.pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun x => tensorSwap A T ≫ x)
        (PicCore.changeParam_snd (U := PicCore.over D.alg) A.alg d)).trans
          (((Category.assoc _ _ _).symm.trans
            (congrArg (fun x => x ≫ d.left) (tensorSwap_snd A T))).trans
              ((Over.comp_left _ _ _ (fst T A.over) d).symm.trans
                (Limits.pullback.lift_snd _ _ _).symm)))

/-- Specializing a family and then swapping amounts to evaluating at the two points. -/
theorem picMap_specializeLine (P : AGp.Bi A D) {T : Over (Sp k)} (d : T ⟶ D.over) :
    (tensorSwap A T).picMap
        (PicCore.specializeLine A.alg (U := PicCore.over D.alg) d P) =
      pairPic P (fst T A.over ≫ d) (snd T A.over) :=
  (Scheme.Hom.picMap_picMap (tensorSwap A T)
    (PicCore.changeParam A.alg (U := PicCore.over D.alg) d) P).trans
      (congrArg (fun g => Scheme.Hom.picMap g P) (tensorSwap_comp_changeParam d))

/-- A twist becomes the pullback of a class from the parameter scheme. -/
theorem picMap_twist (A : AGp (Sp k)) (T : Over (Sp k)) (m : T.left.Pic) :
    (tensorSwap A T).picMap (PicCore.twist A.alg (T := T) m) =
      (fst T A.over).left.picMap m :=
  (Scheme.Hom.picMap_picMap (tensorSwap A T) (Limits.pullback.snd A.alg.π T.hom) m).trans
    (congrArg (fun g => Scheme.Hom.picMap g m) (tensorSwap_snd A T))

/-- If `d` classifies the normalization of `c`, then `c` is the Poincaré family at `d`
plus a class from the base. -/
theorem picMap_tensorSwap_eq {T : Over (Sp k)} (c : PicCore.Lines A.alg T)
    {P : AGp.Bi A D} {d : T ⟶ D.over}
    (hd : PicCore.specializeLine A.alg (U := PicCore.over D.alg) d P =
      PicCore.normalize A.zeroHom c) :
    (tensorSwap A T).picMap c =
      (fst T A.over).left.picMap (PicCore.atBase A.zeroHom c) +
        pairPic P (fst T A.over ≫ d) (snd T A.over) := by
  have h := congrArg (tensorSwap A T).picMap hd
  have hn : (tensorSwap A T).picMap (PicCore.normalize A.zeroHom c) =
      (tensorSwap A T).picMap c -
        (fst T A.over).left.picMap (PicCore.atBase A.zeroHom c) :=
    (congrArg (tensorSwap A T).picMap (PicCore.normalize_apply A.zeroHom c)).trans
      ((map_sub (tensorSwap A T).picMap c _).trans
        (congrArg (fun z => (tensorSwap A T).picMap c - z)
          (picMap_twist A T (PicCore.atBase A.zeroHom c))))
  exact sub_eq_iff_eq_add'.mp (hn.symm.trans (h.symm.trans (picMap_specializeLine P d)))

/-- Every line class on `T × A` comes from a class on `A × T`. -/
theorem exists_lines {T : Over (Sp k)} (q : LineBundle.IsoClass (T ⊗ A.over).left) :
    ∃ c : PicCore.Lines A.alg T, picClass ((tensorSwap A T).picMap c) = q := by
  obtain ⟨e, rfl⟩ := picClass_surjective q
  let W : Over (Sp k) := Over.mk (Limits.pullback.snd A.alg.π T.hom ≫ T.hom)
  let u : W ⟶ T := Over.homMk (Limits.pullback.snd A.alg.π T.hom) rfl
  let v : W ⟶ A.over :=
    Over.homMk (Limits.pullback.fst A.alg.π T.hom) Limits.pullback.condition
  let s : T ⊗ A.over ⟶ W := Over.homMk (tensorSwap A T)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun x => x ≫ T.hom) (tensorSwap_snd A T)).trans
        (Over.w (fst T A.over))))
  have hu : s ≫ u = fst T A.over := Over.OverMorphism.ext (tensorSwap_snd A T)
  have hv : s ≫ v = snd T A.over := Over.OverMorphism.ext (tensorSwap_fst A T)
  have hs : s ≫ lift u v = 𝟙 (T ⊗ A.over) := by
    rw [comp_lift, hu, hv, lift_fst_snd]
  refine ⟨(lift u v).left.picMap e, congrArg picClass ?_⟩
  exact (Scheme.Hom.picMap_picMap (tensorSwap A T) (lift u v).left e).trans
    ((congrArg (fun g => Scheme.Hom.picMap g e) (congrArg Over.Hom.left hs)).trans
      (DFunLike.congr_fun (Scheme.Hom.id_picMap _) e))

/-- The relative Picard class only sees the parameter of the normalization. -/
theorem toRelativePicard_eq_of_specializeLine {T : Over (Sp k)}
    (q : LineBundle.IsoClass (T ⊗ A.over).left) (c : PicCore.Lines A.alg T)
    (hc : picClass ((tensorSwap A T).picMap c) = q) {P : AGp.Bi A D} {d : T ⟶ D.over}
    (hd : PicCore.specializeLine A.alg (U := PicCore.over D.alg) d P =
      PicCore.normalize A.zeroHom c) :
    (PicardSheaf.toRelativePicard A.over).app (.op T) q =
      (PicardSheaf.toRelativePicard A.over).app (.op T)
        (LineBundle.pullbackClass (d ⊗ₘ 𝟙 A.over).left
          (LineBundle.classOf (poincareBundle P))) := by
  have hmul : picClass ((tensorSwap A T).picMap c) =
      LineBundle.pullbackClass (fst T A.over).left
          (picClass (PicCore.atBase A.zeroHom c)) *
        picClass (pairPic P (fst T A.over ≫ d) (snd T A.over)) := by
    rw [picMap_tensorSwap_eq c hd, picClass_add, picClass_picMap]
  refine (congrArg ((PicardSheaf.toRelativePicard A.over).app (.op T))
    (hc.symm.trans hmul)).trans ?_
  exact (RelativePicardBaseTwist.toRelativePicard_baseTwist_class
      A.over (picClass (PicCore.atBase A.zeroHom c))
      (picClass (pairPic P (fst T A.over ≫ d) (snd T A.over)))).trans
    (congrArg ((PicardSheaf.toRelativePicard A.over).app (.op T))
      (pullbackClass_poincareBundle P d).symm)

/-- A homogeneous line class algebraically trivial on each geometric fibre is represented
by a parameter of the Poincaré family, after sheafification. -/
theorem exists_poincareSheafClass_of_neutral {P : AGp.Bi A D} (r : AGp.Bi.Rep P)
    (bi : AGp.IsBi A D P) {T : Over (Sp k)}
    (q : (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T))
    (c : PicCore.Lines A.alg T) (hc : picClass ((tensorSwap A T).picMap c) = q.val)
    (hn : PicCore.Neutral A.alg c) :
    ∃ d : T ⟶ D.over, poincareSheafClass (poincareBundle_homogeneous bi) d =
      (toSheafify (Scheme.fppfTopology.over (Sp k))
        (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T) q := by
  have hn' : PicCore.Neutral A.alg (PicCore.normalize A.zeroHom c) :=
    (PicCore.neutral_normalize A.zeroHom c).mpr hn
  obtain ⟨d, hd, -⟩ := PicCore.RepresentsZero.universal r
    (PicCore.normalize A.zeroHom c) hn' (PicCore.based_normalize A.zeroHom c)
  refine ⟨d, homogeneousPicardSheafInclusion_injective A.over T ?_⟩
  exact (homogeneousPicardSheafInclusion_toSheafify A.over T
    (poincareClass (poincareBundle_homogeneous bi) d)).trans
      ((toRelativePicard_eq_of_specializeLine q.val c hc (d := d) (P := P) hd).symm.trans
        (homogeneousPicardSheafInclusion_toSheafify A.over T q).symm)

end SectionConjecture.AV.Bridge
