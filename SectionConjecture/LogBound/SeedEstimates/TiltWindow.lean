import SectionConjecture.LogBound.SeedEstimates.PreparedTilt
import SectionConjecture.LogBound.SeedEstimates.TiltOpen
import SectionConjecture.LogBound.SeedEstimates.LandingSource
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp

/-!
# A cold window on the open of the shifted jet chart

Take the intersection before selecting the compact landing. This gives
the identity Betti change and the chart comparison at every return in
the same source window, including both of its moving tapes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags Matrix SeedCategory.Pivot

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {s : LivePlan (admissible d B.selection) E}
    {h a R : ℕ} {T : FlagData K h} {t : FrameData T a R}
    {Y : Panel 2 E.1 (PeriodFlags.Ix h a R)}
    {p : CentralPlan (admissible d B.selection) E Y (shiftedFlag T a R) s}

set_option maxHeartbeats 400000 in
/-- All marks in the chosen window satisfy the specialization equality
required by the logarithm comparison. The ordering and degrees are fixed
before the compact family of marks. -/
theorem PreparedTilt.chart_window (c : PreparedTilt p)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (chart : JetChart t E.1) :
    let l := c.cols.cold.live
    ∃ x : E.1.A, x ≠ 0 ∧
      ∃ (n m : ℕ) (e : Fin m ≃ l.root.n.α) (k : Fin m → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ w ∈ W, E.1.eval w x ≠ 0) →
      ∃ win : (l.table π onto).Window l.plan, (∃ hm : win.m = m,
        win.order = (finCongr hm).trans e ∧ win.deg = k ∘ finCongr hm) ∧
        win.W = {z | z.y ∈ W} ∧ win.b = 1 ∧ win.N = n ∧ win.Specializes ∧ win.SourceGoal ∧
        ∀ z ∈ win.W, p.evaluate (E.1.eval z.y) = (chart.target (E.1.eval z.y)).shift (R : ℤ) := by
  intro l
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨x, hx, agree⟩ := p.shifted_jet_open (LivePlan.onChart (B := B) s) chart
  obtain ⟨_, _, y, hy, n, m, e, k, land⟩ :=
    LivePlan.landing_source.{0,0} (B := B) l π onto 1
  refine ⟨x * y, mul_ne_zero hx hy, n, m, e, k, ?_⟩
  intro W nonempty compact reg
  have both (w) (hw : w ∈ W) : E.1.eval w x ≠ 0 ∧ E.1.eval w y ≠ 0 := by
    simpa only [_root_.map_mul, ne_eq, mul_eq_zero, not_or] using reg w hw
  obtain ⟨_, _, _, _, _, _, _, win, order, window, hb, hn, spec, src, _⟩ :=
    land W nonempty compact (fun w hw => (both w hw).2)
  refine ⟨win, order, window, hb, hn, spec, src, ?_⟩
  intro z hz
  rw [window] at hz
  exact agree _ (both z.y hz).1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
