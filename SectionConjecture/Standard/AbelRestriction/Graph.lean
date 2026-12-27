import SectionConjecture.Standard.PointedAlbanese
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral

/-!
# Graphs as specializations of the diagonal

For a smooth proper curve every graph is a relative effective Cartier divisor. We pull
back a chosen line and section defining the diagonal, so that its Picard class is
literally the one in the definition of the Abel family.
-/

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (star Lines specializeLine restrictLine
  normalize RepresentsZero toOver)

namespace SectionConjecture.JacobianExistence.AbelRestriction

attribute [local implicit_reducible] SFT.prod

noncomputable section

variable {k : Type} [Field k] {Y T U : SchFT k}
/-- The constant family on the curve with parameter scheme `T`. -/
def constant (T : SchFT k) : Y.X.Pic →+ Lines Y (PicCore.over T) :=
  (pullback.fst Y.π T.π).picMap

/-- The section of the second projection given by a map to the curve. -/
def graph (t : T ⟶ Y) : T.X ⟶ pullback Y.π T.π :=
  (SFT.pair t (𝟙 T)).hom

/-- The graph evaluates to the chosen map in the first factor. -/
@[reassoc (attr := simp)]
lemma graph_fst (t : T ⟶ Y) : graph t ≫ pullback.fst _ _ = t.hom :=
  SFT.pair_fst_hom t (𝟙 T)

/-- The graph is a section of the second projection. -/
@[reassoc (attr := simp)]
lemma graph_snd (t : T ⟶ Y) : graph t ≫ pullback.snd _ _ = 𝟙 T.X :=
  (SFT.pair_snd_hom t (𝟙 T)).trans SFT.id_hom

/-- A change of parameter leaves the curve coordinate unchanged. -/
@[reassoc (attr := simp)]
lemma change_fst (Y : SchFT k) (t : T ⟶ U) :
    PicCore.changeParam Y (toOver t) ≫ pullback.fst Y.π U.π = pullback.fst Y.π T.π :=
  PicCore.changeParam_fst Y (toOver t)

/-- The second projection after a change of parameter. -/
@[reassoc (attr := simp)]
lemma change_snd (Y : SchFT k) (t : T ⟶ U) :
    PicCore.changeParam Y (toOver t) ≫ pullback.snd Y.π U.π = pullback.snd Y.π T.π ≫ t.hom :=
  PicCore.changeParam_snd Y (toOver t)

/-- Changing the parameter gives a Cartesian square over the parameter scheme. -/
lemma changeParam_cart (Y : SchFT k) (t : T ⟶ U) :
    IsPullback (PicCore.changeParam Y (toOver t)) (pullback.snd Y.π T.π)
      (pullback.snd Y.π U.π) t.hom := by
  refine IsPullback.of_right ?_ (PicCore.changeParam_snd Y (toOver t))
    (IsPullback.of_hasPullback Y.π U.π)
  rw [t.over, change_fst]
  exact IsPullback.of_hasPullback ..

/-- The graph is the inverse image of the diagonal under change of parameter. -/
lemma graph_cart (t : T ⟶ Y) :
    IsPullback t.hom (graph t) (pullback.diagonal Y.π)
      (PicCore.changeParam Y (toOver t)) := by
  refine .of_bot ?_ (pullback.hom_ext ?_ ?_) (changeParam_cart Y t)
  · rw [pullback.diagonal_snd, graph_snd]
    exact .of_vert_isIso ⟨by simp⟩
  · simp
  · simp

/-- The diagonal, viewed as a line bundle in a family, specializes to the graph, including
at the constant section. Regularity after base change follows from smoothness of the curve. -/
lemma graph_cut [Smooth Y.π] [IsProper Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    (F : (pullback Y.π Y.π).Line) (s : (pullback Y.π Y.π).Raw) (hs : F.Reg s)
    (hΔ : (pullback.diagonal Y.π).IsHypersurface s) (t : T ⟶ Y) :
    ∃ (G : (pullback Y.π T.π).Line) (v : (pullback Y.π T.π).Raw),
      Scheme.pic _ G = specializeLine Y (toOver t) (Scheme.pic _ F) ∧
      G.Reg v ∧ (∀ x, IsRegular (v x)) ∧ (graph t).IsHypersurface v := by
  let j := PicCore.changeParam Y (toOver t)
  have cut := hΔ.pull (graph_cart t)
  have dim (x) : (pullback.snd Y.π T.π).rdim x = 1 :=
    (Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback Y.π T.π) x).trans (hd _)
  exact ⟨j.lineMap F, j.rawMap s, (j.picMap_pic F).symm, hs.pull j,
    cut.regular (Scheme.Hom.cartier_section dim (graph_snd t)), cut⟩

/-- A constant family remains constant after change of parameter. -/
lemma specialize_constant (t : T ⟶ U) (H : Y.X.Pic) :
    specializeLine Y (toOver t) (constant (Y := Y) U H) = constant (Y := Y) T H := by
  simp only [specializeLine, constant, Scheme.Hom.picMap_picMap, change_fst]

/-- Evaluation of a constant family on the graph of a map. -/
lemma graph_constant (t : T ⟶ Y) (H : Y.X.Pic) :
    (graph t).picMap (constant (Y := Y) T H) = t.hom.picMap H := by
  rw [constant, Scheme.Hom.picMap_picMap, graph_fst]

/-- Pulling a constant point out of the diagonal yields the same fixed line on every base. -/
lemma specialize_constant_point (T : SchFT k) (q : star k ⟶ Y) (F : Lines Y (PicCore.over Y)) :
    specializeLine Y (toOver (T.toBase ≫ q)) F =
      constant (Y := Y) T ((PicCore.slice Y q).hom.picMap F) := by
  simp only [specializeLine, constant, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [PicCore.changeParam_fst, Category.assoc]
    change _ = _ ≫ (SFT.pair (𝟙 Y) (Y.toBase ≫ q)).hom ≫ (SFT.fst _ _).hom
    rw [SFT.pair_fst_hom, SFT.id_hom, Category.comp_id]
    rfl
  · rw [PicCore.changeParam_snd, Category.assoc]
    change _ ≫ (T.toBase ≫ q).hom = _ ≫ (SFT.pair (𝟙 Y) (Y.toBase ≫ q)).hom ≫
      (SFT.snd _ _).hom
    rw [SFT.pair_snd_hom, SFT.comp_hom, SFT.comp_hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ q.hom) (pullback.condition (f := Y.π) (g := T.π)).symm

/-- Evaluating the family from the second factor at the first recovers the family. -/
lemma graph_fst_specialize_snd (P : Lines Y (PicCore.over U)) :
    (graph (SFT.fst Y U)).picMap (specializeLine Y (toOver (SFT.snd Y U)) P) = P := by
  have e : graph (SFT.fst Y U) ≫ PicCore.changeParam Y (toOver (SFT.snd Y U)) = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [SFT.fst]
    · simp [SFT.snd]
  rw [specializeLine, Scheme.Hom.picMap_picMap, e, Scheme.Hom.id_picMap]
  rfl

/-- A rigidified family evaluates to zero at the constant graph of its base point. -/
lemma graph_base_specialize (q : star k ⟶ Y) (t : T ⟶ U)
    (P : Lines Y (PicCore.over U)) (h : PicCore.Based Y q P) :
    (graph (T.toBase ≫ q)).picMap (specializeLine Y (toOver t) P) = 0 := by
  have e : graph (T.toBase ≫ q) = PicCore.sliceLeft Y q (PicCore.over T) := by
    apply pullback.hom_ext
    · rw [graph_fst]
      exact (PicCore.sliceLeft_fst q (PicCore.over T)).symm
    · rw [graph_snd]
      exact (PicCore.sliceLeft_snd q (PicCore.over T)).symm
  rw [e]
  exact h.specialize (toOver t)

end

end SectionConjecture.JacobianExistence.AbelRestriction
