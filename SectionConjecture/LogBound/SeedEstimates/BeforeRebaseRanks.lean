import SectionConjecture.LogBound.SeedEstimates.RankedWindows
import SectionConjecture.LogBound.SeedEstimates.TiltOpen

/-!
# Choose the two null ranks and the jet comparison before rebasing

Composing a central plan with an injective inverse image preserves the
null space on every tape. If the arrow is the identity on de Rham
coordinates it preserves evaluation on every ring-valued chart as well.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres MarkedWires PeriodFlags

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}

set_option maxHeartbeats 400000 in
theorem CentralPlan.comap_identity {I : Type} [DecidableEq I] [Fintype I]
    {X Y : Panel 2 D.1 I} {F : ModuleFlag K I} (p : CentralPlan ok D Y F s)
    (f : X.Map Y) (hd : f.dR = 1) :
    ∃ q : CentralPlan ok D X F s,
      (∀ {L : Type} [Field L] (φ : D.1.A →+* L), q.evaluate φ = p.evaluate φ) ∧
      ∀ (U : ModuleFlag ℂ s.root.n) r, q.read.nullStep U r = p.read.nullStep U r := by
  have inj : Injective (f.dR.map D.1.val).mulVec := by
    rw [hd, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
    intro x y eq
    simpa only [one_mulVec] using eq
  have aux : ∃ q : CentralPlan ok D X (F.comap (f.dR.map D.1.val)) s,
      (∀ {L : Type} [Field L] (φ : D.1.A →+* L), q.evaluate φ = p.evaluate φ) ∧
      ∀ (U : ModuleFlag ℂ s.root.n) r, q.read.nullStep U r = p.read.nullStep U r := by
    refine ⟨.comap f inj p, ?_, null_comap f inj p⟩
    intro L _ φ
    change (p.evaluate φ).comap (f.dR.map φ) = _
    rw [hd, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), ModuleFlag.comap_one]
  rwa [hd, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), ModuleFlag.comap_one] at aux

variable {h d R : ℕ} {T : FlagData K h} {t : FrameData T d R}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- No display, splitting, torsion offset or compact set occurs in the
choice of the three regularity tests. -/
theorem CentralPlan.before_rebase_ranks_eval
    (p : CentralPlan ok D Y (shiftedFlag T d R) s)
    (charts : s.ReturnCharts) (c : JetChart t D.1) :
    ∃ e : D.1.A, e ≠ 0 ∧
      ∀ {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} (f : X.Map Y), f.dR = 1 →
      ∃ q : CentralPlan ok D X (shiftedFlag T d R) s,
        (∀ φ : D.1.A →+* ℂ, q.evaluate φ = p.evaluate φ) ∧
        (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ e ≠ 0 →
          q.evaluate φ = (c.target φ).shift (R : ℤ)) ∧
        ∀ (a : DisplayColumns q) (b : a.u.Basis) {band : CentralBand}
          (forgotten : a.u.forgotten.α → ℝ)
          (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
          {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
          (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan)
          (v w : EmbeddingReturn D.1),
          wb.b = 1 → wa.b = 1 → D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 →
            Bare.Window.KernelRanks (a.side b forgotten poly) wb wa v w := by
  have hc : ∀ u ∈ s.plan.inputs, u.seed.OnChart := fun u hu => (charts u hu).some.onChart
  obtain ⟨x, hx, active⟩ := p.active_null_open hc
  obtain ⟨y, hy, dormant⟩ := p.dormant_null_open charts
  obtain ⟨z, hz, agree⟩ := p.shifted_jet_open hc c
  have hn : x * y ≠ 0 := fun he => (mul_ne_zero hx hy) (by rw [← _root_.map_mul, he, _root_.map_zero])
  refine ⟨x * y * z, mul_ne_zero hn hz, ?_⟩
  intro X f hd
  obtain ⟨q, ev, same⟩ := p.comap_identity f hd
  refine ⟨q, fun φ => ev φ, ?_, ?_⟩
  · intro L _ φ hφ
    rw [_root_.map_mul, mul_ne_zero_iff] at hφ
    exact (ev φ).trans (agree φ hφ.2)
  intro a b band forgotten poly ι _ π onto wb wa v w hb ha hv hw
  simp only [_root_.map_mul, mul_ne_zero_iff] at hv hw
  apply Bare.Window.KernelRanks.of_identity (a.side b forgotten poly) hb ha
  · intro r
    change (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark v) r =
      (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark w) r
    rw [LivePlan.activeAtMark, LivePlan.activeAtMark, a.cold.active v, a.cold.active w,
      a.kernelRank_cold b forgotten poly, a.kernelRank_cold b forgotten poly, same, same]
    exact active v w hv.1.1 hw.1.1 r
  · intro r
    have one (u : EmbeddingReturn D.1) :
        (a.side b forgotten poly).kernelRank (quiescent (a.cold.live.root.shot u).H) r =
          Module.finrank ℂ (p.read.nullStep (s.root.shot u).M.F r) := by
      have eq := congrArg (fun U : ModuleFlag ℂ a.cold.live.root.n =>
        (a.side b forgotten poly).kernelRank U r) (a.cold.dormant u)
      refine eq.trans ((a.kernelRank_cold b forgotten poly _ r).trans ?_)
      rw [PointComparison.H, quiescent_mu, same]
    exact (one v).trans ((dormant v w hv.1.2 hw.1.2 r).trans (one w).symm)

set_option maxHeartbeats 400000 in
/-- No display, splitting, torsion offset or compact set occurs in the
choice of the three regularity tests. -/
theorem CentralPlan.before_rebase_ranks
    (p : CentralPlan ok D Y (shiftedFlag T d R) s)
    (charts : s.ReturnCharts) (c : JetChart t D.1) :
    ∃ e : D.1.A, e ≠ 0 ∧
      ∀ {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} (f : X.Map Y), f.dR = 1 →
      ∃ q : CentralPlan ok D X (shiftedFlag T d R) s,
        (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ e ≠ 0 →
          q.evaluate φ = (c.target φ).shift (R : ℤ)) ∧
        ∀ (a : DisplayColumns q) (b : a.u.Basis) {band : CentralBand}
          (forgotten : a.u.forgotten.α → ℝ)
          (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
          {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
          (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan)
          (v w : EmbeddingReturn D.1),
          wb.b = 1 → wa.b = 1 → D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 →
            Bare.Window.KernelRanks (a.side b forgotten poly) wb wa v w := by
  obtain ⟨e, he, get⟩ := p.before_rebase_ranks_eval charts c
  refine ⟨e, he, ?_⟩
  intro X f hd
  obtain ⟨q, _, reg, ranks⟩ := get f hd
  exact ⟨q, reg, ranks⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
