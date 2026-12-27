import SectionConjecture.Standard.AbelRestriction.Vanishing
import SectionConjecture.Standard.AbelRestriction.Translation
import SectionConjecture.Standard.AbelRestriction.DirectImage
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Marking

/-!
# A line on the Picard scheme from determinants of sections

Choose a single sufficiently positive twist of the universal family. The graph of
the curve coordinate and the constant graph of the marked point give two additions
to the same line. Their section sequences have the same left term, so its determinant
cancels. The remaining terms recover the universal family up to a line pulled back
from the curve, which is determined by the zero section.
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

/-- Simultaneous vanishing for the universal line and its twist by the fixed section. -/
lemma common_twist [IsProjective Y.π] [Flat Y.π] (P : Lines Y (PicCore.over T)) (Q : Y.X.Pic) :
    ∃ (H : Y.X.Pic) (V W : (pullback Y.π T.π).Line),
      Scheme.pic _ V = P + constant (Y := Y) T H ∧
      Scheme.pic _ W = (P + constant (Y := Y) T H) + constant (Y := Y) T Q ∧
      RelativeAcyclic (pullback.snd Y.π T.π) V ∧
      RelativeAcyclic (pullback.snd Y.π T.π) W := by
  have := IsProjective.isProper Y.π
  obtain ⟨J, hJ⟩ := IsProjective.exists_isAmple Y.π
  let X := pullback Y.π T.π
  let a := pullback.fst Y.π T.π
  obtain ⟨L, hL⟩ := X.pic_surjective P
  obtain ⟨N, hN⟩ := X.pic_surjective (P + constant (Y := Y) T Q)
  obtain ⟨n, hv, hw⟩ := ((eventually_acyclic_family Y T L J hJ).and
    (eventually_acyclic_family Y T N J hJ)).exists
  refine ⟨Y.X.pic (J ^ n), a.lineMap (J ^ n) * L, a.lineMap (J ^ n) * N, ?_, ?_, hv, hw⟩
  · rw [Scheme.pic_mul, hL, add_comm, ← Scheme.Hom.picMap_pic]
    exact congrArg (P + ·) (show a.picMap (Y.X.pic (J ^ n)) =
      constant (Y := Y) T (Y.X.pic (J ^ n)) from rfl)
  · rw [Scheme.pic_mul, hN, ← Scheme.Hom.picMap_pic, ← add_assoc, add_comm _ P]
    rfl

/-- Comparison of the two section sequences with common left term `L`. The rank in
the correction term is the rank after adding the moving section. -/
lemma compare_sections {X S : Scheme.{0}} {f : X ⟶ S} [IsProper f] [Flat f]
    [IsLocallyNoetherian S] [ConnectedSpace S] {L : X.Line} (ha : RelativeAcyclic f L)
    {G B : X.Line} {s t : X.Raw} {z b : S ⟶ X}
    (hz : z ≫ f = 𝟙 S) (hs : G.Reg s) (hr : ∀ x, IsRegular (s x))
    (hG : z.IsHypersurface s)
    (hb : b ≫ f = 𝟙 S) (ht : B.Reg t) (hd : ∀ x, IsRegular (t x))
    (hB : b.IsHypersurface t)
    (hz' : b.picMap (X.pic L + X.pic B) = 0) (R : S.Pic) :
    ∃ m : ℕ, detPush f (X.pic L + X.pic G + f.picMap R) -
      detPush f (X.pic L + X.pic B) = z.picMap (X.pic L + X.pic G) + m • R := by
  obtain ⟨n, hn⟩ := ha.vb_fwd
  obtain ⟨hLG, ez⟩ := detPush_cut ha hn z hz hs hr hG
  obtain ⟨_, eb⟩ := detPush_cut ha hn b hb ht hd hB
  refine ⟨n + 1, ?_⟩
  have eg : X.pic L + X.pic G = X.pic (G * L) := (add_comm _ _).trans (X.pic_mul G L).symm
  have eq : X.pic L + X.pic B = X.pic (B * L) := (add_comm _ _).trans (X.pic_mul B L).symm
  rw [eq] at hz'
  rw [eg, eq, detPush_twist hLG, ez, eb, hz', add_zero]
  abel

set_option maxHeartbeats 400000 in
/-- For a sufficiently positive twist, the determinant of sections on the parameter
scheme supplies the desired Mumford bundle. -/
lemma restrict_polar_of_acyclic [Smooth Y.π] [IsProper Y.π] [GeometricallyConnected Y.π]
    (hd : ∀ z, Y.π.rdim z = 1) (q : PicCore.star k ⟶ Y)
    {D : AGp (Sp k)} [ConnectedSpace D.alg.X] {P : Lines Y (PicCore.over D.alg)}
    (r : RepresentsZero Y q D P) (α : Y ⟶ D.alg)
    (F : (pullback Y.π Y.π).Line) (s : (pullback Y.π Y.π).Raw) (hs : F.Reg s)
    (hΔ : (pullback.diagonal Y.π).IsHypersurface s)
    (hα : specializeLine Y (toOver α) P =
      PicCore.normalize (T := PicCore.over Y) q
        (Scheme.pic (pullback Y.π (PicCore.over Y).hom) F - specializeLine Y (toOver (Y.toBase ≫ q)) (Scheme.pic _ F)))
    (H : Y.X.Pic) (V W : (pullback Y.π D.alg.π).Line)
    (hV : Scheme.pic _ V = P + constant (Y := Y) D.alg H)
    (hW : Scheme.pic _ W = (P + constant (Y := Y) D.alg H) +
      constant (Y := Y) D.alg ((PicCore.slice Y q).hom.picMap (Scheme.pic _ F)))
    (hv : RelativeAcyclic (pullback.snd Y.π D.alg.π) V)
    (hw : RelativeAcyclic (pullback.snd Y.π D.alg.π) W) :
    restrictLine α (polarLine D (detPush (pullback.snd Y.π D.alg.π) (Scheme.pic _ W))) = P := by
  let T := Y.prod D.alg
  let p := SFT.fst Y D.alg
  let e := SFT.snd Y D.alg
  let β := translate (D := D) α
  let X := pullback Y.π T.π
  let f := pullback.snd Y.π T.π
  let b := T.toBase ≫ q
  let C := (pullback Y.π Y.π).pic F
  let Q := (PicCore.slice Y q).hom.picMap C
  let L := (PicCore.changeParam Y (toOver e)).lineMap V
  have hl : RelativeAcyclic f L := acyclic_pull hv (changeParam_cart Y e)
  have hL : X.pic L = specializeLine Y (toOver e) (P + constant (Y := Y) D.alg H) := by
    rw [← hV]
    rfl
  obtain ⟨G, v, hg, hgs, hgr, hgcut⟩ := graph_cut hd F s hs hΔ p
  obtain ⟨B, w, hb, hbs, hbr, hbcut⟩ := graph_cut hd F s hs hΔ b
  have hB : X.pic B = constant (Y := Y) T Q :=
    hb.trans (specialize_constant_point T q C)
  have fixed : (graph b).picMap (X.pic L + X.pic B) = 0 := by
    rw [hB, hL]
    exact graph_eval_fixed q P r.based H Q
  obtain ⟨R, hR⟩ := translate_family r α C hα H
  change Scheme.pic (pullback Y.π (PicCore.over D.alg).hom) W = _ at hW
  have hβ : specializeLine Y (toOver β) (Scheme.pic _ W) =
      X.pic L + X.pic G + f.picMap (p.hom.picMap R) := by
    rw [hL, hg, hW]
    exact hR
  have he : specializeLine Y (toOver e) (Scheme.pic _ W) = X.pic L + X.pic B := by
    rw [hB, hL, hW, map_add, specialize_constant]
    rfl
  have := D.alg.π.noetherian_dom
  have := T.π.noetherian_dom
  have : ConnectedSpace T.X := GeometricallyConnected.connectedSpace (pullback.snd Y.π D.alg.π)
    (pullback.snd Y.π D.alg.π).isOpenMap
  obtain ⟨n, hn⟩ := compare_sections hl (graph_snd p) hgs hgr hgcut
    (graph_snd b) hbs hbr hbcut fixed (p.hom.picMap R)
  have move : (graph p).picMap (X.pic L + X.pic G) =
      P + constant (Y := Y) D.alg (H + (pullback.diagonal Y.π).picMap C) := by
    rw [hL, hg]
    exact graph_eval_move P H C
  apply polar_of_translate r α _ (H + (pullback.diagonal Y.π).picMap C + n • R)
  rw [detPush_pull hw (changeParam_cart Y β), detPush_pull hw (changeParam_cart Y e)]
  change detPush f (specializeLine Y (toOver β) (Scheme.pic _ W)) -
    detPush f (specializeLine Y (toOver e) (Scheme.pic _ W)) = _
  rw [hβ, he, hn, move, map_add (constant (Y := Y) D.alg) _ (n • R), map_nsmul, add_assoc]
  rfl

end

end SectionConjecture.JacobianExistence.AbelRestriction
