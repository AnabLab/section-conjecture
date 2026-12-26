import SectionConjecture.LogBound.CalibratedSides.Profile
import SectionConjecture.LogBound.GridInputs.Thermal
import SectionConjecture.LogBound.Variation.Inputs
import SectionConjecture.LogBound.Variation.Estimate
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RankEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Capacity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepositProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ImmersionExistenceProofs

/-!
# Endpoint distances for a marked seed

[M], lines 7883–7913, and [A, H.10]. The scalar comparison only
needs real boundary values one and zero. The two applications of
the distance estimate retain the normalization by the degree of
the roof. After the reduction, apply the Hodge profile uniformly
on the indicated neighbourhood of a compact patch.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Anchor

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Filter Topology Schanuel Schanuel.CAT Schanuel.MovingFlags
open Circuit Arena SurfaceMetric SurfaceEnergy LimitStates HodgeBounds
open HodgeBounds.ShearCalibration HodgeBounds.AnnularComparison
open scoped Alphabet

section Capacity

variable {U : TopologicalSpace.Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} (r : Roof p) {x y : r.T} {l : ℝ}

/-- The cost per sheet for scalar values one and zero on the
two families of holes. -/
def capacity (x y : r.T) (l : ℝ) : ℝ :=
  r.tab x y l (fun _ => (1 : ℝ)) (fun _ => 0)

/-- A uniform resistance estimate for the scalar problem alone. -/
def UnitCapacity : Prop :=
  ∃ C > (0 : ℝ), ∀ {U : TopologicalSpace.Opens ℂ}, (U : Set ℂ)ᶜ.Finite →
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}
      (r : Roof p) {x y : r.T} {l : ℝ}, Twins U (r.b x) (r.b y) l →
      1 ≤ C * (Real.log (dist (r.b x : ℂ) (r.b y : ℂ)) - l) * capacity r x y l

/-- First take distance to the anchor, then distance to the
common value on the second group of holes. -/
theorem capacity_le_tab (h : Twins U (r.b x) (r.b y) l)
    {X : Type 1} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] (a b : deck r.b → X) (z : X) (s t : ℝ)
    (ha : ∀ γ, dist (a γ) z = s) (hb : ∀ γ, dist (b γ) z = t) :
    (s-t)^2 * capacity r x y l ≤ r.tab x y l a b := by
  have := Portage.holds
  have := Fresh.holds
  have := MeromorphicJets.ImmersionExistence.holds
  have := Fresh.pure
  let := Fintype.ofFinite (deck r.b)
  have hp := (Portage.clean r).duo_legal h
  have first := fee_dist_le hp (Sum.elim a b) z
  have second := fee_dist_le hp (fun i => dist (Sum.elim a b i) z) t
  let e : deck r.b ⊕ deck r.b → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have read : (fun i => dist (dist (Sum.elim a b i) z) t) = |s-t| • e := by
    funext i
    cases i <;> simp [e, ha, hb, Real.dist_eq]
  have step := second.trans first
  rw [read, (Fresh.scalar hp).scale, sq_abs] at step
  rw [capacity, Roof.tab, Roof.tab, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right step (by positivity)

/-- Recover the estimate for all metric targets required by
OAI's Hodge norm estimate. -/
theorem scalar_test (h : UnitCapacity) : SurfaceMetric.ScalarTest.{1} := by
  obtain ⟨C, hC, unit⟩ := h
  refine ⟨C, hC, ?_⟩
  intro U fin S _ _ p r x y l twins X _ _ _ _ _ _ a b z s t ha hb
  have sep : Real.exp l < dist (r.b x : ℂ) (r.b y : ℂ) :=
    lt_of_le_of_lt (by linarith [Real.exp_pos l]) twins.sep
  have hl := (Real.lt_log_iff_exp_lt ((Real.exp_pos l).trans sep)).mpr sep
  have base := mul_le_mul_of_nonneg_left (unit fin r twins) (sq_nonneg (s-t))
  rw [mul_one, mul_left_comm] at base
  exact base.trans (mul_le_mul_of_nonneg_left (capacity_le_tab r twins a b z s t ha hb)
    (mul_nonneg hC.le (sub_nonneg.mpr hl.le)))

end Capacity

/-- The local recovery law used inside `GridInputs.rank`,
before specialization to rank-two transport. -/
theorem recovery : ShearCalibration.ThermalRecoveryLaw := by
  have balance := @balance_holds Portage.holds TabIsometry.holds Arena.Facts.holds
    H6Bound.holds SurfaceEnergy.JetCost.Amplification.holds DoubleLeakage.holds
    GridInputs.edge GridInputs.initial
  have calibration := @shortCalibration_holds GlobalRecentering.holds Primed.holds
    Guarded.holds Arena.Facts.holds Expo.FinitePricing.holds ArenaPricing.holds
    CoverDepthLaw.holds Hoist.holds Hull.holds Jet.Anchorage.holds Jet.Harbors.holds
    Jet.SquareFrame.holds Jet.EdgeShort.holds Jet.LoopError.holds negativeDrift_holds balance
  exact @rankBound_holds Guarded.holds Ideals.holds Arena.Facts.holds calibration

/-- The full Hodge estimate from the grid comparison, the
field energy bound, and the scalar capacity estimate. -/
theorem profile (h : UnitCapacity) : HodgeNormEstimate := by
  have := FullBandLaws.holds
  have := Vec.Variations.holds
  have := Vec.Meter.holds
  have := Vec.Speed.holds
  have := Vec.MoreSpeed.holds
  have := StateSpace.ContragredientLaw.holds
  have := StateSpace.IntegerLaw.holds
  have coat : Coat := profileCalibration_holds Variation.inputs
  have solvent : ExistenceOfBudgets := existenceOfBudgets_holds Variation.inputs Variation.fieldEstimate
  exact @hodgeNormEstimate_holds Plank.holds Keel.holds Hoist.holds Hull.holds
    (scalar_test h) H6Bound.holds CyclicCoordinates.Claims.holds CoverDepthLaw.holds
    ArenaPricing.holds Expo.FinitePricing.holds coat solvent recovery

section Grid

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] {α : Type} {Z : ThermalSequence α}
    {N : ℕ} {t : Therm} {W : Square Z.B t}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}

/-- The marker estimate is independent of the scalar comparison.
It is uniform in the whole region, before the chart is chosen. -/
theorem marker (grid : GridBounds Z.K N W) (I : Type) [Finite I] :
    IsExternalMark Z.K t (chime I W) := by
  have := FullBand.BandStepComparison.holds
  have := StateSpace.TensorFacts.holds
  have := FullBand.Core.holds
  have := AmbientSpace.AmbientFacts.holds
  have := StateSpace.CoreFacts.holds
  obtain ⟨speed, good⟩ := grid.1
  exact chime_played Z.trace (good.good (by simp [Grid.In])) (FullBand.StepAt.cfamily fun _ => grid.2)

omit [OriginalSpaceLaws] [Arena.Facts] [Fintype I] [DecidableEq I] in
theorem single_width (K : Region) :
    width (AllReal (fun _ : Unit => I) → Word K) = width (Keys I K) :=
  width_congr (duetRack I K).flat.toEquiv.symm

omit [OriginalSpaceLaws] [Arena.Facts] [Digit] in
theorem distance_test {v r k d : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ Real.log k)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : |d ^ 2 - t.width ^ 2 * v| ≤ t.width ^ 2 * (r ^ 2 * Real.log k)) :
    t.width * √v ≤ d + t.width * (r * √(Real.log k)) := by
  have := t.width_nonneg
  rw [← sub_le_iff_le_add']
  apply le_trans (le_abs_self _)
  rw [abs_sub_comm]
  apply CalibratedSides.distance hd (by positivity) (by positivity)
  rw [mul_pow, Real.sq_sqrt hv, mul_pow, mul_pow, Real.sq_sqrt hk]
  exact h

/-- The pair of anchor tests used before the seed is reindexed.
They also hold after any permutation of its labels. -/
def Tests {A : Arena} {K : Region} (t : Therm) (k r : ℝ) (x : A (Keys I K)) : Prop :=
  ∀ σ : Equiv.Perm (Keys I K),
    t.width * √(width (AllReal (fun _ : Unit => I) → Word (K.high 0))) ≤
      dist (run σ x) (A.anchor _ t.l) + t.width * (r * √(Real.log k)) ∧
    t.width * √(width (AllReal (fun _ : Unit => I) → Word (K.low 0))) ≤
      dist (run σ x) (A.anchor _ t.u) + t.width * (r * √(Real.log k))

omit [OriginalSpaceLaws] [DecidableEq I] in
theorem tests {A : Arena} {K : Region} {x : A (Keys I K)} {k r : ℝ}
    (hk : 0 ≤ Real.log k) (hr : 0 ≤ r)
    (p : Payout t x (width (Keys I (K.high 0))) (r ^ 2 * Real.log k)) :
    Tests t k r x := by
  intro σ
  rw [single_width, single_width, blown, blown]
  refine ⟨distance_test (width_nonneg _) hk hr dist_nonneg p.cold,
    distance_test (width_nonneg _) hk hr dist_nonneg ?_⟩
  have hot := p.hot
  rw [show width (Keys I K) = _ from K.width_chop (I × Bool) 0, add_sub_cancel_right] at hot
  exact hot

/-- The compact neighbourhood is common to all errors and
all admissible regions. The unmarked comparison state uses the
same grid and the same region as the marked one. -/
theorem uniform (grid : GridBounds Z.K N W) (pay : ProfileBounds Z.K t (E.deposit W))
    {s : Set T} (hs : IsCompact s) (D : ℝ) :
    ∃ u ∈ 𝓝ˢ s, ∀ r e : ℝ, 0 < r → 0 < e → ∀ᶠ j in Z.B.U, ∀ K : Region,
      width (Keys I K) ≤ D * Real.log (Z.K.height j) →
        (Caps t.l t.u (chime I W j K) ∧
          dist (chime I W j K) (podium _ t (I × Bool) K 0) ≤ e * √(Real.log (Z.K.height j))) ∧
        ∀ x, P.base x ∈ u → P.Admits D (Z.K.height j) x →
          Tests t (Z.K.height j) r (E.deposit W j K x) := by
  obtain ⟨u, hu, payout⟩ := pay hs D
  refine ⟨u, hu, fun r e hr he => ?_⟩
  filter_upwards [marker grid I e he, payout (r^2) (by positivity)] with j mark payout'
  exact fun K hK => ⟨mark K, fun x hx hx' =>
    tests (Z.trace.log_pos j).le hr.le (payout' K hK x hx hx')⟩

/-- Read both tests in the original coordinates of a grid line.
There is no loss for a phase or a choice of representative. The
marker tolerance is separate from the anchor tolerance. -/
theorem endpoints (h : UnitCapacity) (grid : GridBounds Z.K N W)
    (punctured : P.Punctured) (plays : E.Plays N) {s : Set T} (hs : IsCompact s) (D : ℝ) :
    ∃ u ∈ 𝓝ˢ s, ∀ r e : ℝ, 0 < r → 0 < e → ∀ᶠ j in Z.B.U, ∀ K : Region,
      width (Keys I K) ≤ D * Real.log (Z.K.height j) →
        dist ((StateSpace.cfamily fun _ : I => Vec.line W j 0 0).restrict (K.all _))
          (podium _ t (I × Bool) K 0) ≤ e * √(Real.log (Z.K.height j)) ∧
        ∀ x, P.base x ∈ u → P.Admits D (Z.K.height j) x →
          let y := (Vec.assign (E.B x) (Vec.line W j 0) (E.F x)).restrict (K.all _)
          t.width * √(width (AllReal (fun _ : Unit => I) → Word (K.high 0))) ≤
            dist y ((Z.B.arena j).anchor _ t.l) + t.width * (r * √(Real.log (Z.K.height j))) ∧
          t.width * √(width (AllReal (fun _ : Unit => I) → Word (K.low 0))) ≤
            dist y ((Z.B.arena j).anchor _ t.u) + t.width * (r * √(Real.log (Z.K.height j))) := by
  obtain ⟨u, hu, bound⟩ := uniform grid (profile h Z grid punctured plays).2 hs D
  refine ⟨u, hu, fun r e hr he => ?_⟩
  filter_upwards [bound r e hr he] with j hj
  intro K hK
  obtain ⟨mark, payout⟩ := hj K hK
  constructor
  · simpa only [chime, Vec.line, sub_zero] using! mark.2
  intro x hx hx'
  have result := payout x hx hx' (Equiv.refl _)
  rw [blown, blown] at result
  exact result

end Grid

end

end SectionConjecture.LogBound.SeedEstimates.Anchor
