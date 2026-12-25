import SectionConjecture.AbelianVarieties.PicComparison
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PicBridge
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.HomogeneousBaseTwists
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous

/-!
# The Poincaré bundle in the homogeneous Picard functor

A Poincaré class on `A × D` in the `AGp` model gives a line bundle on `D × A` in the
sheaf model. Its two rigidifications give the normalizations at zero. Biadditivity makes
the bundle homogeneous because translation changes its class by a pullback from the
parameter scheme. The resulting family distinguishes parameters over every test scheme.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction

open OAI.AlgebraicGeometry.FormalGeometry.Completion.RelativePicard.Construction

namespace SectionConjecture.AV.Bridge

variable {k : Type} [Field k] {A D : AGp (Sp k)}

/-- The swap `D × A ⟶ A × D`. -/
noncomputable def swapMap (A D : AGp (Sp k)) :
    (D.over ⊗ A.over).left ⟶ (A.prod D).alg.X :=
  Limits.pullback.lift (f := A.alg.π) (g := D.alg.π)
    (snd D.over A.over).left (fst D.over A.over).left
    ((Over.w (snd D.over A.over)).trans (Over.w (fst D.over A.over)).symm)

/-- Swapping the factors sends the section `(d, a)` to `(a, d)`. -/
theorem lift_left_comp_swapMap {T : Over (Sp k)} (d : T ⟶ D.over) (a : T ⟶ A.over) :
    (lift d a).left ≫ swapMap A D =
      Limits.pullback.lift (f := A.alg.π) (g := D.alg.π) a.left d.left
        ((Over.w a).trans (Over.w d).symm) := by
  apply Limits.pullback.hom_ext (f := A.alg.π) (g := D.alg.π)
  · erw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst]
    exact congrArg Over.Hom.left (lift_snd d a)
  · erw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
    exact congrArg Over.Hom.left (lift_fst d a)

/-- `P` pulled back along `(d, a) : T ⟶ D × A`. -/
noncomputable def pairPic (P : AGp.Bi A D) {T : Over (Sp k)}
    (d : T ⟶ D.over) (a : T ⟶ A.over) : T.left.Pic :=
  ((lift d a).left ≫ swapMap A D).picMap P

/-- A map to `G.over`, as a section. -/
noncomputable def overSec {G : AGp (Sp k)} {T : Over (Sp k)} (a : T ⟶ G.over) : Sec G T.hom :=
  ⟨a.left, Over.w a⟩

/-- Multiplication of test-scheme points is addition of sections. -/
theorem overSec_mul {G : AGp (Sp k)} {T : Over (Sp k)} (a b : T ⟶ G.over) :
    overSec (a * b) = overSec a + overSec b := Sec.ext rfl

/-- Pullback along a pair of points agrees with evaluation of the class. -/
theorem pairPic_eq_eval (P : AGp.Bi A D) {T : Over (Sp k)}
    (d : T ⟶ D.over) (a : T ⟶ A.over) :
    pairPic P d a = P.eval (overSec a) (overSec d) := by
  rw [AGp.Bi.eval, Sec.hom_tup]
  exact congrArg (fun g => Scheme.Hom.picMap g P) (lift_left_comp_swapMap d a)

/-- Evaluation at a pair commutes with a change of test scheme. -/
theorem picMap_pairPic (P : AGp.Bi A D) {T T' : Over (Sp k)} (t : T' ⟶ T)
    (d : T ⟶ D.over) (a : T ⟶ A.over) :
    t.left.picMap (pairPic P d a) = pairPic P (t ≫ d) (t ≫ a) := by
  rw [pairPic, pairPic, Scheme.Hom.picMap_picMap, ← Category.assoc, ← Over.comp_left,
    comp_lift]

/-- Evaluating at the two projections gives the transposed class. -/
theorem pairPic_fst_snd (P : AGp.Bi A D) :
    pairPic P (fst D.over A.over) (snd D.over A.over) = (swapMap A D).picMap P := by
  rw [pairPic, lift_fst_snd, Over.id_left, Category.id_comp]

/-- A biadditive class is additive in the abelian variety coordinate. -/
theorem pairPic_mul {P : AGp.Bi A D} (bi : AGp.IsBi A D P) {T : Over (Sp k)}
    (d : T ⟶ D.over) (a b : T ⟶ A.over) :
    pairPic P d (a * b) = pairPic P d a + pairPic P d b := by
  rw [pairPic_eq_eval, pairPic_eq_eval, pairPic_eq_eval, overSec_mul]
  exact bi.add_left _ _ _

/-- The Poincaré bundle, with the dual factor first. -/
noncomputable def poincareBundle (P : AGp.Bi A D) :
    OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles.LineBundle
      (D.over ⊗ A.over).left :=
  toLineBundle ((swapMap A D).picMap P).rep

/-- The Poincaré bundle is trivial along `D × {0}`. -/
theorem poincareBundle_normalizedAtAbelianZero {P : AGp.Bi A D} (r : AGp.Bi.Rep P) :
    Nonempty (((poincareBundle P).pullback
      (lift (𝟙 D.over) (1 : D.over ⟶ A.over)).left).sheaf ≅
        structureModule D.over.left) := by
  refine (picMap_eq_zero_iff _ _).mp ?_
  rw [Scheme.Hom.picMap_picMap, lift_left_comp_swapMap]
  exact r.based

/-- The Poincaré bundle is trivial along `{0} × A`. -/
theorem poincareBundle_normalizedAtDualZero {P : AGp.Bi A D} (r : AGp.Bi.Rep P) :
    Nonempty (((poincareBundle P).pullback
      (lift (1 : A.over ⟶ D.over) (𝟙 A.over)).left).sheaf ≅
        structureModule A.over.left) := by
  refine (picMap_eq_zero_iff _ _).mp ?_
  rw [Scheme.Hom.picMap_picMap, lift_left_comp_swapMap]
  have hz := AGp.Bi.Rep.zero_right r (Sec.identity A)
  rw [AGp.Bi.eval, Sec.hom_tup] at hz
  exact hz

/-- Pullback in the parameter gives the family with that parameter. -/
theorem pullbackClass_poincareBundle (P : AGp.Bi A D) {U : Over (Sp k)}
    (f : U ⟶ D.over) :
    LineBundle.pullbackClass (f ⊗ₘ 𝟙 A.over).left
        (LineBundle.classOf (poincareBundle P)) =
      picClass (pairPic P (fst U A.over ≫ f) (snd U A.over)) := by
  change LineBundle.pullbackClass (f ⊗ₘ 𝟙 A.over).left
    (picClass ((swapMap A D).picMap P)) = _
  rw [← picClass_picMap, ← pairPic_fst_snd P, picMap_pairPic, tensorHom_fst,
    tensorHom_snd, Category.comp_id]

/-- Translation changes the family by a class pulled back from the base. -/
theorem pairPic_translation {P : AGp.Bi A D} (bi : AGp.IsBi A D P) {U : Over (Sp k)}
    (f : U ⟶ D.over) (a : U ⟶ A.over) :
    (UnbundledPicard.translation A.over a).left.picMap
        (pairPic P (fst U A.over ≫ f) (snd U A.over)) =
      (fst U A.over).left.picMap (pairPic P f a) +
        pairPic P (fst U A.over ≫ f) (snd U A.over) := by
  rw [picMap_pairPic, picMap_pairPic, ← pairPic_mul bi, ← Category.assoc,
    UnbundledPicard.translation_fst, UnbundledPicard.translation_snd]

/-- The bundle of a biadditive class defines a homogeneous Picard class. -/
theorem poincareBundle_homogeneous {P : AGp.Bi A D} (bi : AGp.IsBi A D P) :
    UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)) := by
  intro U f a
  let x := pairPic P (fst U A.over ≫ f) (snd U A.over)
  have hq : (PicardSheaf.relativePicardPresheaf A.over).map f.op
      (LineBundle.classOf (poincareBundle P)) = picClass x :=
    pullbackClass_poincareBundle P f
  have ht : LineBundle.pullbackClass (UnbundledPicard.translation A.over a).left
      (picClass x) =
        LineBundle.pullbackClass (fst U A.over).left (picClass (pairPic P f a)) *
          picClass x := by
    rw [← picClass_picMap, pairPic_translation bi, picClass_add, picClass_picMap]
  refine (congrArg ((PicardSheaf.toRelativePicard A.over).app (.op U))
    ((congrArg (LineBundle.pullbackClass
      (UnbundledPicard.translation A.over a).left) hq).trans ht)).trans ?_
  exact (RelativePicardBaseTwist.toRelativePicard_baseTwist_class
      A.over (picClass (pairPic P f a)) (picClass x)).trans
    (congrArg ((PicardSheaf.toRelativePicard A.over).app (.op U)) hq.symm)

/-- The family determines its parameter, for every test scheme `T`. -/
theorem eq_of_pairPic_eq {P : AGp.Bi A D} (r : AGp.Bi.Rep P) {T : Over (Sp k)}
    {d d' : T ⟶ D.over}
    (e : pairPic P (fst T A.over ≫ d) (snd T A.over) =
      pairPic P (fst T A.over ≫ d') (snd T A.over)) : d = d' := by
  refine Over.OverMorphism.ext (congrArg Sec.hom
    (AGp.Bi.Rep.faithful r (overSec d) (overSec d') ?_))
  intro X s t w x
  let u : Over.mk s ⟶ T := Over.homMk t w
  let v : Over.mk s ⟶ A.over := Over.homMk x.hom x.over
  have h := congrArg (lift u v).left.picMap e
  rw [picMap_pairPic, picMap_pairPic, lift_snd, lift_fst_assoc, lift_fst_assoc,
    pairPic_eq_eval, pairPic_eq_eval] at h
  exact h

/-- The isomorphism class of a family determines the parameter. -/
theorem poincareBundle_lineClass_injective {P : AGp.Bi A D} (r : AGp.Bi.Rep P)
    (T : Over (Sp k)) :
    Function.Injective fun t : T ⟶ D.over =>
      LineBundle.pullbackClass (t ⊗ₘ 𝟙 A.over).left
        (LineBundle.classOf (poincareBundle P)) := by
  intro d d' e
  change LineBundle.pullbackClass _ _ = LineBundle.pullbackClass _ _ at e
  rw [pullbackClass_poincareBundle, pullbackClass_poincareBundle] at e
  exact eq_of_pairPic_eq r (picClass_injective e)

end SectionConjecture.AV.Bridge
