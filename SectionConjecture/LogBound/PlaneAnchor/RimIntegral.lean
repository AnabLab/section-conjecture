import SectionConjecture.LogBound.PlaneAnchor.ChainBlocks
import SectionConjecture.LogBound.PlaneAnchor.MeasuredPaths
import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary

/-!
# Reading a waist in the measured plane marking

For trperiod, Lemma `lem:gen`, C2.13 of #2721, a single closed arc
in the affine fibre suffices to evaluate the loop on each measured column.
Its readings in the complete fibre need not be a coordinate vector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic Geo Betti PeriodBounds MarkedSystems
open PlaneAnchor
open scoped unitInterval

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n) (s : H.Mark)

set_option maxHeartbeats 400000 in
private theorem integral_on_loop [Comparison]
    {x : (P.loops s).Y.ratPt} (δ : Path x x)
    (f : ℝ → (P.loops s).Y.ratPt) (smooth : SmoothOn f (Set.Icc 0 1))
    (path : ∀ t : I, f t = δ t) (k : n) :
    (∑ i, algebraMap ℚ ℂ (loopValue (δ.map (P.toFull s).continuous)
      (Cell.singleB _ ℚ 1 P.X (P.m.b s i))) * P.matrix s i k) =
      ∫ t in (0 : ℝ)..1, chartDensity f ((P.cart s).hom.appTop.hom P.x)
        ((P.cart s).hom.appTop.hom P.y) ((P.cart s).hom.appTop.hom P.p)
        ((P.cart s).hom.appTop.hom P.q) ((P.cart s).hom.appTop.hom (P.A k)) t := by
  have := P.smooth
  obtain ⟨z, cycle, cl, read⟩ := P.readings.path_column s k
  have column : (cochain ℂ (P.loops s).Y.ratPt).cl z =
      ∑ i, P.matrix s i k • (pull ℂ (P.toFull s)).H 1 (P.fullClass s i) := by
    refine cl.trans (Finset.sum_congr rfl fun i _ => congrArg (P.matrix s i k • ·) ?_)
    change Cell.singleB _ ℂ 1 (P.loops s).Y ((P.loops s).v.pullB ℂ 1 (P.loops s).h
      (Cell.pullB _ ℂ 1 (Cell.singleMap P.j) ((Cell.single P.X).castB _ 1 ℚ ℂ (P.m.b s i)))) = _
    rw [P.projection, Cell.Along.singleB_pullB_cart, Cell.singleB_pullB, ← pullH_comp_apply]
    rfl
  refine Eq.trans (b := pathEval δ z) ?_ ?_
  · rw [← loopValue_cl δ cycle, column, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [loopValue_smul, smul_eq_mul, loopValue_pull, fullClass, Cell.singleB_castB,
      extendH_apply, loopValue_post]
    exact mul_comm _ _
  obtain ⟨w, hx, hy, hw⟩ := generator_of_ring P.hd (P.readings.fib s) (P.cart s)
    (P.projection s) P.x P.y P.p P.q P.A P.w P.hx P.hy k
  change (P.readings.forms s k).ω = _ at hw
  refine (read x x δ f smooth path).trans ?_
  rw [hw]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  let b := (P.cart s).hom.appTop.hom
  exact density_on_charts (Y := (P.readings.fib s).Y) (f := f) (smooth ht)
    (b P.x) (b P.y) (b P.p) (b P.q) (b (P.A k)) (P.cop.map b) w hx hy

set_option maxHeartbeats 400000 in
/-- Read an arbitrary closed chain in the original measured columns.
A single mark and the same change of coordinates serve every edge. -/
theorem chain_integral [Comparison] {l : ℕ} [IsAffine (P.loops s).Y.X]
    (gen : let b := (P.cart s).hom.appTop.hom
      Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj (P.loops s).Y.π) ![b P.x, b P.y]))
    {x : P.X.pt (Sp.pt (H.eval s))} (γ : Path x x) (F : n → Fin l → ℝ → ℂ)
    (row : let b := (P.cart s).hom.appTop.hom
      Clock.RealizesRow (Y := (P.loops s).Y) (b P.x) (b P.y) (b P.p) (b P.q)
        (fun j => b (P.A j)) (P.toFull s) F (fun w => pathEval γ w))
    (k : n) (hc : ∀ j, ContinuousOn (F k j) (Set.Icc 0 1)) :
    (∑ i, algebraMap ℚ ℂ (loopValue γ (Cell.singleB _ ℚ 1 P.X (P.m.b s i))) *
      P.matrix s i k) = ∑ j, ∫ t in (0 : ℝ)..1, F k j t := by
  obtain ⟨hn, R, closed, read⟩ := row
  let δ := Clock.loop R.edge hn closed
  have eq (i : n) :
      loopValue (δ.map (P.toFull s).continuous) (Cell.singleB _ ℚ 1 P.X (P.m.b s i)) =
        loopValue γ (Cell.singleB _ ℚ 1 P.X (P.m.b s i)) := by
    obtain ⟨w, hw, he⟩ := Cx.cl_surj (Cell.singleB _ ℚ 1 P.X (P.m.b s i))
    erw [← he, ← loopValue_pull (P.toFull s), Cx.Hom.H_cl _ hw,
      Clock.loop_value R.edge hn closed (hw.map _), loopValue_cl _ hw]
    exact read w hw
  have h := P.integral_on_loop s δ (Clock.join R.edge)
    (R.coords.smooth hn gen R.analytic) (Clock.loop_apply R.edge hn closed) k
  simp_rw [eq] at h
  refine h.trans ?_
  exact (R.pieces hn).integral k hc

set_option maxHeartbeats 400000 in
/-- C2.13 of #2721, trperiod, Lemma `lem:gen`. Multiply the original
period matrix by the rational readings of the rim in the complete
curve. The result is the integral in the original time of the arc. -/
theorem rim_integral [Comparison] [IsAffine (P.loops s).Y.X]
    (gen : let b := (P.cart s).hom.appTop.hom
      Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj (P.loops s).Y.π) ![b P.x, b P.y]))
    {x : P.X.pt (Sp.pt (H.eval s))} (γ : Path x x) (F : n → ℝ → ℂ)
    (row : let b := (P.cart s).hom.appTop.hom
      Clock.RealizesRow (Y := (P.loops s).Y) (b P.x) (b P.y) (b P.p) (b P.q)
        (fun j => b (P.A j)) (P.toFull s) (n := 1) (fun j _ => F j) (fun w => pathEval γ w))
    (k : n) (hc : ContinuousOn (F k) (Set.Icc 0 1)) :
    (∑ i, algebraMap ℚ ℂ (loopValue γ (Cell.singleB _ ℚ 1 P.X (P.m.b s i))) *
      P.matrix s i k) = ∫ t in (0 : ℝ)..1, F k t := by
  simpa only [Fintype.sum_unique] using
    P.chain_integral s gen γ (fun j (_ : Fin 1) => F j) row k (fun _ => hc)

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
