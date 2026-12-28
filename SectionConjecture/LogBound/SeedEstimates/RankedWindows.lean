import SectionConjecture.LogBound.SeedEstimates.DormantKernel
import SectionConjecture.LogBound.SeedEstimates.TiltWindow
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts

/-!
# Choosing the rank and flag tests before the compact windows

Both centres use the same adapted integral diagram. The order and the
degree list are chosen once. Two windows cut out of the resulting open
can be used independently, with different compact sets of marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags Matrix SeedCategory.Pivot
open JointPlan.Centres Restriction.Basis MarkedWires

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {s : LivePlan (admissible d B.selection) E}
    {h a R : ℕ} {T : FlagData K h} {t : FrameData T a R}
    {Y : Panel 2 E.1 (PeriodFlags.Ix h a R)}
    {p : CentralPlan (admissible d B.selection) E Y (shiftedFlag T a R) s}
    (c : PreparedTilt p) (b : c.cols.u.Basis)
    {band : CentralBand} (forgotten : c.cols.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)

local notation "side" => c.cols.side b forgotten poly

set_option maxHeartbeats 400000 in
/-- The cuts and the common open are independent of the choices of
compact sets. The rank test applies to any pair of returns on this open,
even when the two windows are different. -/
theorem PreparedTilt.ranked_windows
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (chart : JetChart t E.1)
    (down : ∀ i j, b.moving i j ≠ 0 → c.cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, b.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ c.cols.marker i) :
    let l := c.cols.cold.live
    b.MovingCuts c.cols.marker forgotten ∧ b.SaturatedCuts c.cols.marker ∧
    ∃ x : E.1.A, x ≠ 0 ∧
      (∀ (wb wa : (l.table π onto).Window l.plan) (v w : EmbeddingReturn E.1),
        wb.b = 1 → wa.b = 1 → E.1.eval v.y x ≠ 0 → E.1.eval w.y x ≠ 0 →
        Bare.Window.KernelRanks side wb wa v w) ∧
      ∃ (n m : ℕ) (e : Fin m ≃ l.root.n.α) (k : Fin m → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ w ∈ W, E.1.eval w x ≠ 0) →
      ∃ win : (l.table π onto).Window l.plan, (∃ hm : win.m = m,
        win.order = (finCongr hm).trans e ∧ win.deg = k ∘ finCongr hm) ∧
        win.W = {z | z.y ∈ W} ∧ win.b = 1 ∧ win.N = n ∧ win.Specializes ∧ win.SourceGoal ∧
        ∀ z ∈ win.W, E.1.eval z.y x ≠ 0 ∧
          p.evaluate (E.1.eval z.y) = (chart.target (E.1.eval z.y)).shift (R : ℤ) := by
  intro l
  obtain ⟨cut, he⟩ := WireSide.cut_of_adapted side c.cols.marker down back
  have hcuts : b.MovingCuts c.cols.marker forgotten ∧ b.SaturatedCuts c.cols.marker := by
    rw [← he]
    exact ⟨cut.moving, cut.saturated⟩
  obtain ⟨x, hx, ranks⟩ := c.cols.kernelRanks_of_charts b forgotten poly s.returnCharts
  have hx' : x ≠ 0 := fun eq => hx (by rw [eq, map_zero])
  obtain ⟨y, hy, n, m, e, k, get⟩ := c.chart_window π onto chart
  have good (v) (hv : E.1.eval v (x * y) ≠ 0) : E.1.eval v x ≠ 0 ∧ E.1.eval v y ≠ 0 := by
    rwa [_root_.map_mul, mul_ne_zero_iff] at hv
  refine ⟨hcuts.1, hcuts.2, x * y, mul_ne_zero hx' hy, ?_, n, m, e, k, ?_⟩
  · intro wb wa v w hb ha hv hw
    exact ranks π onto wb wa v w hb ha (good _ hv).1 (good _ hw).1
  · intro W hw hc reg
    obtain ⟨win, order, mem, hb, hN, spec, src, eq⟩ :=
      get W hw hc (fun v hv => (good _ (reg v hv)).2)
    refine ⟨win, order, mem, hb, hN, spec, src, fun v hv => ⟨?_, eq v hv⟩⟩
    exact reg v.y (by rw [mem] at hv; exact hv)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
