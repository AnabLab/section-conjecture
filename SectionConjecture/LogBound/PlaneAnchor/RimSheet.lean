import SectionConjecture.LogBound.PlaneAnchor.MeasuredTrials
import SectionConjecture.LogBound.PlaneAnchor.NeckChains
import SectionConjecture.LogBound.PlaneAnchor.PlanePartials
import SectionConjecture.LogBound.PlaneAnchor.RimIntegral
import SectionConjecture.LogBound.PlaneAnchor.SheetEvaluation
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The period of a positive turn at a node

For trperiod, Lemma `lem:gen`, C2.13 of #2721, use the affine
coordinates of the measured plane to lift the entire plane fibre.
The lifted rim reads the slope in every column of the original marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry MvPolynomial Filter
open OAI.NumberTheory.Transcendence Geo Betti PeriodBounds MarkedSystems
open PlaneAnchor Node

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Node.Chart S G} {F : Pencil S G} {y : S × G × ℂ} {r : ℝ} {u v : ℂ}

private theorem rim_density_continuous (W : C.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    {A : (S × G × ℂ) × ℂ × ℂ → ℂ} (hA : Continuous fun z => A (y, z)) :
    ContinuousOn (fun t => spin * C.density A (y, traverse u v spin t)) (Set.Icc 0 1) := by
  let q := fun t : ℝ => (y, traverse u v spin t)
  have hq : Continuous q := by unfold q Node.traverse; fun_prop
  simp only [Chart.density, Node.density, div_one]
  intro t ht
  obtain ⟨_, hx, hy⟩ := traverse_bounds u v spin (by simp [spin]) ht
  have h : AnalyticAt ℂ C.xy (q t) :=
    W.inverse _ (max_le (hx.trans hu) (hy.trans hv))
  have hj := analyticAt_jacobian (analyticAt_fst.comp h) (analyticAt_snd.comp h)
  have ha : ContinuousAt (fun w => A (y, C.xy (q w))) t :=
    hA.continuousAt.comp (h.continuousAt.comp hq.continuousAt)
  exact (continuousAt_const.mul (ha.mul (hj.continuousAt.comp hq.continuousAt))).continuousWithinAt

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n) (s : H.Mark)

set_option maxHeartbeats 400000 in
/-- C2.13 of #2721, trperiod, Lemma `lem:gen`. On this sheet the
projected rim reads the actual waist coefficient, with the given
ordering of the adjoint numerators. -/
theorem rim_sheet [Comparison] {f : MvPolynomial (Fin 2) H.A} (pres : P.Presentation f)
    (g : n → MvPolynomial (Fin 2) H.A) (hg : ∀ j, P.A j = planeEval P.V P.x P.y (g j))
    {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ} {p : S} {a : G} {c τ : ℂ}
    {R : Node.Reading C p a B u v c} (D : R.Realization F y τ)
    (W : C.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (he : ∀ z : ℂ × ℂ, F.equation (y, z) = eval₂ (H.eval s) ![z.1, z.2] f)
    (hb : ∀ j (z : ℂ × ℂ), B j (y, z) = eval₂ (H.eval s) ![z.1, z.2] (g j))
    (hd : ∀ z : F.fibre y, DifferentiableAt ℂ F.equation (y, z.val)) :
    ∃ k : F.fibre y ≃ₜ (P.loops s).Y.ratPt,
      (∀ z, (P.atFibre s P.x (k z), P.atFibre s P.y (k z)) = z.val) ∧
      ∀ j, (∑ i, algebraMap ℚ ℂ
        (loopValue (D.cylinder.rimLoop.map ((P.toFull s).comp ⟨k, k.continuous⟩).continuous)
          (Cell.singleB _ ℚ 1 P.X (P.m.b s i))) * P.matrix s i j) = R.slope j y := by
  have := pres.aff
  have emb := plane_embedding P.V P.x P.y pres.gen
  have image (z : ℂ × ℂ) : z ∈ F.fibre y ↔
      ∃ w : P.V.pt (Sp.pt (H.eval s)), w.val.evalΓ P.x = z.1 ∧ w.val.evalΓ P.y = z.2 := by
    change F.equation (y, z) = 0 ↔ _
    rw [he]
    simpa only [Sp.toRingHom_pt] using
      plane_solutions P.V P.x P.y f pres.gen pres.ker (Sp.pt (H.eval s)) z.1 z.2
  obtain ⟨k, ev⟩ := P.sheet_evaluation (s := s) (F := F) (t := y) (B := B)
    (P.cart s) (P.loops s).h emb image f g pres.xdir pres.ydir hg
    (fun z => plane_partials (H.eval s) f (hd z) (Eventually.of_forall he))
    (fun z j => hb j z.val)
  refine ⟨k, ev.coords, fun j => ?_⟩
  obtain ⟨aff, gen⟩ := plane_generators (H.eval s) (P.cart s) P.x P.y pres.gen
  let b := v * (y.2.2 * (C.h y / (u * v)))
  have hbr : ‖b‖ ≤ r := by
    unfold b
    rw [← D.scale, norm_mul, Complex.norm_exp]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr D.negative.le)).trans hv
  have cont : Continuous fun z => B j (y, z) := by
    have h : Continuous (fun z : ℂ × ℂ => ![z.1, z.2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    simp only [hb, eval₂_eq_eval_map]
    exact (MvPolynomial.continuous_eval (MvPolynomial.map (H.eval s) (g j))).comp h
  let k' : C(F.fibre y, (P.loops s).Y.ratPt) := ⟨k, k.continuous⟩
  let γ := D.cylinder.rimLoop.map ((P.toFull s).comp k').continuous
  let density := fun l t => spin * C.density (B l) (y, traverse u b spin t)
  have row := (D.rim_piece ev W hu hv).waist_row (P.toFull s)
  refine (P.rim_integral s gen γ density row j
    (rim_density_continuous (A := B j) W hu hbr cont)).trans ?_
  have integral := (D.integrals j).2
  rw [D.scale] at integral
  exact integral

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
