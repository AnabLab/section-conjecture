import SectionConjecture.LogBound.SeedEstimates.DormantColumns
import SectionConjecture.LogBound.SeedEstimates.DisplayKernel
import SectionConjecture.LogBound.SeedEstimates.AdmissibleCharts

/-!
# Forgotten ranks on a common chart open

For the dormant tape we use the original gauge in each input chart.
The final open is the intersection of the opens for the two tapes.
It is fixed before the windows, returns and levels are chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function Module JointPlan.Centres MarkedWires

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}

/-- Use the actual charts, including the gauge adapted at the original mark. -/
def LivePlan.ReturnCharts (s : LivePlan ok D) : Prop :=
  ∀ u ∈ s.plan.inputs, Nonempty (Seed.Charts (fun v : EmbeddingReturn D.1 => D.1.eval v.y) u.seed)

theorem LivePlan.returnCharts {d : Subtype P} {N : Generators d} {B : Tests N}
    (s : LivePlan (admissible d B.selection) D) : s.ReturnCharts :=
  fun u hu => (s.allowed u hu).some.seed_charts

namespace CentralPlan

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : Panel 2 D.1 I} {Y : Panel 2 D.1 J} {F : ModuleFlag K I}

private theorem dormant_agrees (f : X.Map Y) :
    (⟨f.dR, f.β⟩ : Arrow D.1.A (FI.of I) (FI.of J)).agrees
      (fun p : EmbeddingReturn D.1 => D.1.eval p.y) (fun p => p.shot X) (fun p => p.shot Y) :=
  Arrow.OverAgrees (i := FI.of I) (j := FI.of J) (U := .plain X) (V := .plain Y)
    (φ := fun p : EmbeddingReturn D.1 => D.1.eval p.y) ⟨f.dR, f.β⟩ (RingHom.id _) id
    (plain_map f) (fun _ => rfl)

set_option maxHeartbeats 400000 in
theorem dormantColumns (p : CentralPlan ok D X F s) (h : s.ReturnCharts) :
    DormantColumns (fun v : EmbeddingReturn D.1 => D.1.eval v.y) (fun v => v.shot X) := by
  have : IsNoetherianRing D.1.A := Algebra.FiniteType.isNoetherianRing D.1.E D.1.A
  induction p with
  | sp _ t _ _ _ => exact t.dormantColumns h
  | @plus _ _ _ _ _ _ X Y _ _ s t l r hl hr =>
    have a := hl (fun u hu => h u (List.mem_append_left t.plan.inputs hu))
    have b := hr (fun u hu => h u (List.mem_append_right s.plan.inputs hu))
    rw [show (fun v : EmbeddingReturn D.1 => v.shot (X.sum Y)) =
      (fun v => (v.shot X).sum (v.shot Y)) from funext fun v => v.shot_sum X Y]
    exact a.plus b
  | map f epi l ih =>
    exact (ih h).map _ (dormant_agrees f) ((f.dR_surj D.1.val).mpr epi)
  | comap f mono l ih =>
    exact (ih h).comap _ (dormant_agrees f) ((f.dR_inj D.1.val).mpr mono)

set_option maxHeartbeats 400000 in
theorem dormant_null_open (p : CentralPlan ok D X F s) (h : s.ReturnCharts) :
    ∃ e : D.1.A, D.1.val e ≠ 0 ∧ ∀ (v w : EmbeddingReturn D.1),
      D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 → ∀ r,
        finrank ℂ (p.read.nullStep (s.root.shot v).M.F r) =
        finrank ℂ (p.read.nullStep (s.root.shot w).M.F r) := by
  induction p with
  | sp =>
    refine ⟨1, by simp, fun _ _ _ _ _ => ?_⟩
    simp only [read]
    apply congrArg (fun V : Submodule ℂ (_ → ℂ) => finrank ℂ V)
    exact (RationalRead.null_start _ _).trans (RationalRead.null_start _ _).symm
  | @plus _ _ _ _ _ _ _ _ _ _ s t l q hl hq =>
    obtain ⟨x, hx, a⟩ := hl (fun u hu => h u (List.mem_append_left t.plan.inputs hu))
    obtain ⟨y, hy, b⟩ := hq (fun u hu => h u (List.mem_append_right s.plan.inputs hu))
    refine ⟨x * y, by rw [map_mul]; exact mul_ne_zero hx hy, fun v w hv hw r => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at hv hw
    exact (l.read.null_join q.read (s.root.shot v).M.F (t.root.shot v).M.F r).trans
      ((congrArg₂ (· + ·) (a v w hv.1 hw.1 r) (b v w hv.2 hw.2 r)).trans
        (l.read.null_join q.read (s.root.shot w).M.F (t.root.shot w).M.F r).symm)
  | comap f mono l ih =>
    obtain ⟨e, he, a⟩ := ih h
    refine ⟨e, he, fun v w hv hw r => ?_⟩
    rw [null_comap, null_comap, a v w hv hw r]
  | map f epi l ih =>
    obtain ⟨x, hx, a⟩ := ih h
    obtain ⟨y, hy, b⟩ := (l.dormantColumns h).rank_open D.1.val D.1.inj
    obtain ⟨z, hz, c⟩ := ((CentralPlan.map f epi l).dormantColumns h).rank_open D.1.val D.1.inj
    refine ⟨x * (y * z), by simp only [map_mul]; exact mul_ne_zero hx (mul_ne_zero hy hz),
      fun v w hv hw r => ?_⟩
    simp only [map_mul, mul_ne_zero_iff] at hv hw
    exact RationalRead.same_after f.β (l.dormant v) (l.dormant w)
      ((CentralPlan.map f epi l).dormant v) ((CentralPlan.map f epi l).dormant w) r
      (a v w hv.1 hw.1 r) (b v w hv.2.1 hw.2.1 r) (c v w hv.2.2 hw.2.2 r)

end CentralPlan

namespace DisplayColumns

variable {h d R : ℕ} {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {p : CentralPlan ok D Y F s}
    (a : DisplayColumns p) (b : a.u.Basis) {band : CentralBand}
    (forgotten : a.u.forgotten.α → ℝ) (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)

set_option maxHeartbeats 400000 in
theorem kernelRanks_of_charts (charts : s.ReturnCharts) :
    ∃ e : D.1.A, D.1.val e ≠ 0 ∧ ∀ {ι : Type} [Finite ι]
      (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
      (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan) (v w : EmbeddingReturn D.1),
      wb.b = 1 → wa.b = 1 → D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 →
        Bare.Window.KernelRanks (a.side b forgotten poly) wb wa v w := by
  obtain ⟨x, hx, active⟩ := p.active_null_open (fun u hu => (charts u hu).some.onChart)
  obtain ⟨y, hy, dormant⟩ := p.dormant_null_open charts
  refine ⟨x * y, by rw [map_mul]; exact mul_ne_zero hx hy,
    fun {ι} _ π onto wb wa v w hb ha hv hw => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hv hw
  apply Bare.Window.KernelRanks.of_identity (a.side b forgotten poly) hb ha
  · intro r
    change (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark v) r =
      (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark w) r
    rw [LivePlan.activeAtMark, LivePlan.activeAtMark, a.cold.active v, a.cold.active w,
      a.kernelRank_cold b forgotten poly, a.kernelRank_cold b forgotten poly]
    exact active v w hv.1 hw.1 r
  · intro r
    have one (u : EmbeddingReturn D.1) :
        (a.side b forgotten poly).kernelRank (quiescent (a.cold.live.root.shot u).H) r =
          Module.finrank ℂ (p.read.nullStep (s.root.shot u).M.F r) := by
      have eq := congrArg (fun U : ModuleFlag ℂ a.cold.live.root.n =>
        (a.side b forgotten poly).kernelRank U r) (a.cold.dormant u)
      refine eq.trans ((a.kernelRank_cold b forgotten poly _ r).trans ?_)
      rw [PointComparison.H, quiescent_mu]
    exact (one v).trans ((dormant v w hv.2 hw.2 r).trans (one w).symm)

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
