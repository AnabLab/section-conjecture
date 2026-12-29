import SectionConjecture.LogBound.SeedBridge.SectorGate

/-!
# Keep the ranks of the selected presentation

The plan supplied by the change of reference can differ from the original
even for the identity change. Intersect the principal open for changes of
reference with the tests for the actual columns before choosing the towers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires Function
open SAV AV Vertical TorusCharts

attribute [local instance] Clarity.holds

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D D₀ : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {N : Generators D₀} {B : Tests N} {ι : Type} [Finite ι]
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {s : LivePlan (admissible D₀ B.selection) D}


variable {p : CentralPlan (admissible D₀ B.selection) D Y (shiftedFlag H d R) s}

/-- The jet equation and the three rank tests for these very columns. -/
def DisplayColumns.OriginalAt (a : DisplayColumns p) (c : JetChart t D.1) (x : D.1.A) : Prop :=
  (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ x ≠ 0 →
    p.evaluate φ = (c.target φ).shift (R : ℤ)) ∧ a.RankedAt x

set_option maxHeartbeats 400000 in
/-- Restrict the physical gate and all of its specializations to a smaller open. -/
theorem CentralPlan.Reserved.mul {c : JetChart t D.1}
    {closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l)}
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π} {x y : D.1.A}
    (gate : p.Reserved (B := B) c closed π onto x) (hy : y ≠ 0) :
    p.Reserved (B := B) c closed π onto (x * y) := by
  have hx := mul_ne_zero gate.1 hy
  have sub {L : Type} [Field L] (φ : D.1.A →+* L) (hφ : φ (x * y) ≠ 0) : φ x ≠ 0 := by
    rw [_root_.map_mul, mul_ne_zero_iff] at hφ
    exact hφ.1
  obtain ⟨a, b, paths⟩ := gate.2.1
  refine ⟨hx, ⟨a, b, fun W hw hc reg => paths W hw hc (fun z hz => sub _ (reg z hz))⟩, ?_⟩
  intro k _ _ _ _ G n V O T τ U sec P A _ _ _ _ _ _ _ _ ι₀ unit place
  rw [_root_.map_mul, IsUnit.mul_iff] at unit
  have atX := gate.2.2 P ι₀ unit.1 place
  obtain ⟨a', b', legs⟩ := atX.legs
  refine ⟨by rwa [_root_.map_mul, IsUnit.mul_iff], place,
    fun o ho => atX.log o (sub _ ho),
    LivePlan.RebaseRanks.shrink (y := x * y) atX.ranks (fun φ hφ => sub φ hφ),
    atX.landing.shrink hx (fun o ho => sub _ ho), a', b', ?_⟩
  intro r good
  exact legs r (fun u => sub (u.toRingHom.comp ι₀) (good u))

set_option maxHeartbeats 400000 in
/-- Take the moving frames, two null spaces, jet equation and target cuts
on one open, retaining the prescribed desk test as a factor. -/
theorem DisplayColumns.original_open [HodgeMetric.Rules] (a : DisplayColumns p)
    (c : JetChart t D.1)
    (stable : ∀ m z, ∀ w ∈ jetCut h d R m, (Y.P z).val *ᵥ w ∈ jetCut h d R m)
    (u : D.1.A) :
    ∃ y : D.1.A, y ≠ 0 ∧ a.OriginalAt c (u * y) := by
  have charts := s.returnCharts (B := B)
  have hc : ∀ z ∈ s.plan.inputs, z.seed.OnChart := fun z hz => (charts z hz).some.onChart
  obtain ⟨x, hx, active⟩ := p.active_null_open hc
  obtain ⟨y, hy, dormant⟩ := p.dormant_null_open charts
  obtain ⟨z, hz, agree⟩ := p.shifted_jet_open hc c
  obtain ⟨t₀, ht, target⟩ := p.before_rebase_target_ranks charts
  obtain ⟨g, hg, frames⟩ := s.moving_frames_open (B := B)
  have hn : x * y ≠ 0 := fun he => (mul_ne_zero hx hy) (by rw [← _root_.map_mul, he, _root_.map_zero])
  let v₀ := x * y * (z * (t₀ * g))
  have split {L : Type} [Field L] (φ : D.1.A →+* L) (hφ : φ (u * v₀) ≠ 0) :
      φ u ≠ 0 ∧ (φ x ≠ 0 ∧ φ y ≠ 0) ∧ φ z ≠ 0 ∧ φ t₀ ≠ 0 ∧ φ g ≠ 0 := by
    simpa only [v₀, _root_.map_mul, mul_ne_zero_iff] using hφ
  refine ⟨v₀, mul_ne_zero hn (mul_ne_zero hz (mul_ne_zero ht hg)),
    fun φ hφ => agree φ (split _ hφ).2.2.1, ?_, ?_, ?_⟩
  · intro W ne comp reg
    exact frames W ne comp (fun z hz => (split _ (reg z hz)).2.2.2.2)
  · intro v w hv hw
    exact target (Panel.Map.id Y) rfl p (fun _ => rfl) stable v w
      (split _ hv).2.2.2.1 (split _ hw).2.2.2.1
  intro b band forgotten poly ι _ π onto wb wa v w hb ha hv hw
  apply Bare.Window.KernelRanks.of_identity (a.side b forgotten poly) hb ha
  · intro r
    change (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark v) r =
      (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark w) r
    rw [LivePlan.activeAtMark, LivePlan.activeAtMark, a.cold.active v, a.cold.active w,
      a.kernelRank_cold b forgotten poly, a.kernelRank_cold b forgotten poly]
    exact active v w (split _ hv).2.1.1 (split _ hw).2.1.1 r
  · intro r
    have one (u : EmbeddingReturn D.1) :
        (a.side b forgotten poly).kernelRank (quiescent (a.cold.live.root.shot u).H) r =
          Module.finrank ℂ (p.read.nullStep (s.root.shot u).M.F r) := by
      have eq := congrArg (fun U : ModuleFlag ℂ a.cold.live.root.n =>
        (a.side b forgotten poly).kernelRank U r) (a.cold.dormant u)
      refine eq.trans ((a.kernelRank_cold b forgotten poly _ r).trans ?_)
      rw [PointComparison.H, quiescent_mu]
    exact (one v).trans ((dormant v w (split _ hv).2.1.2 (split _ hw).2.1.2 r).trans (one w).symm)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
