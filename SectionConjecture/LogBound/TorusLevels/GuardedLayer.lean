import SectionConjecture.LogBound.TorusLevels.DailyPanel
import SectionConjecture.LogBound.TorusLevels.PairedTour

/-!
# The paired tests at the selected amplitude

Trchoice 378–425, trcal 82–94. Fix the countable exclusions and the
two tests before retaining a slope. Use the same grid for every scalar
probe, the moving orders, and the panel returned for each eligible amplitude.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels
noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
attribute [local instance] panelTrialLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] panelTrialDigit
attribute [local instance] panelTrialArena

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}

  {U₁ : Type} [CommRing U₁] [IsDomain U₁] {mult : ℕ+}
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}
  {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
  (design₀ : GateSequence.CommonDesign r E B t d Y H w z₀ U₁ mult Δ r₀ charge V₀)
  (origin : design₀.Origins)
  (φ₀ : design₀.direct.framed.issue.PhysicalMatching L hv place pair he)

open SeedEstimates.ArchSlice
open JointPlan.Centres Groups MarkedWires MeasuredFlags ProbeProducts
open OAI.NumberTheory.Transcendence PeriodBounds NominatedFrames Restriction
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second
local notation "seq₀" => design₀.direct.framed.issue
set_option quotPrecheck false in
local notation "prices₀" => (seq₀).priced L hv place pair he ((seq₀).toMatching φ₀)
set_option quotPrecheck false in
local notation "tables₀" => (seq₀).registers φ₀

local notation "RQ" => Request (2 * f.π.a) d

variable (q : Selected (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {systems : MarkedWires.Systems} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame systems.shape (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
open scoped Grid Alphabet

local instance guardedLayerInterpolation : InterpolationSystem := recovery.sky
local instance guardedLayerRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)


open SeedEstimates
open Admissible
variable {seeds : CompositeSeeds} {J : ℝ}
  (issue : CompositeIssue design₀ origin seeds J δ Bc)
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

variable {r₁ : WireLimits} {tariff : r₁.Tariff} {bounds : vT.Bounds r₁}
  (orders : ∀ speed, TourFormats.Orders Rv bounds tariff speed)
  {rank : ℕ} (rates : GridInputs.CuspRates N rank)


open LimitStates

set_option maxHeartbeats 400000 in
/-- After choosing the physical sample, the exclusions and tests are shared
by all retained slopes. For each such slope the scalar demands precede
the amplitude. The edge test for scalar probes is imposed on the grid
of the moving order. -/
def GuardedLayer (systems : MarkedWires.Systems) (width : ℝ) (R₀ t₀ : ℕ) : Prop :=
  ∃ (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ) (common arc : ℕ → ℚ → ℚ → ℕ → Prop),
  E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
  (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, common i a s n) ∧
  (∀ a s : ℚ, r.window.admits a s → ∀ n ≥ 2, ∀ᶠ i in y.L.toFilter, arc i a s n) ∧
  ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
  ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
  ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
    (fun i a s m => (prices₀).Listed q u₀ i a s m ∧ PairedReady (y.withEdges common) arc i a s m) a s,
    let slope := fun i => (v.σ i : ℝ)
    y.g.Readings (Register.retained u₀ r.round) r.window.toBand systems.shape (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ slope →
    ∃ (a₀ c₀ : ℝ) (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀)
      (T : y.budget.ListAt a₀ c₀) (len M₀ : sF.Z → ℕ)
      (depth : sF.Z → ℝ) (limit : ℝ),
    let scalar := pB.demands len depth M₀
    let P := y.region ha₀ R T
    ∀ A : P.fields.E.calibration.Amplitudes,
    (∀ᶠ i in y.L.toFilter, (prices₀).PairedAt q u₀ M common arc i (v.α i) (v.σ i) (A.m i)) →
    (∀ᶠ i in y.L.toFilter,
      Calibration.Usable (r := Register.schedule u₀ r.round) P.fields.ok i (A.m i)) →
    (∀ᶠ i in y.L.toFilter,
      Calibration.Usable (r := Register.schedule u₀ r.round)
        (impose P scalar).fields.ok i (A.m i)) →
    Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u₀ r.round).k i))
      y.L.toFilter atTop →
    y.AtOrders (orders y.rates.speed) A.m →
    (∀ᶠ i in y.L.toFilter,
      HodgeState.EdgeTest N (Vec.line y.g.W i 0) (seedHeight u₀ i) (A.m i)) →
    ∀ allowance : sF.Z → ℝ, (∀ x, 0 < allowance x) →
    (∀ᶠ i in y.L.toFilter, ScalarDay z₀ limit (pB.cost len depth M₀)
      (y.thermalSeed i) (Amplitude.dyadic (A.m i)) allowance) →
    Nonempty (OrderPanel design₀ origin φ₀ q u₀ M y v pB issue systems width R₀ t₀ A.m)

set_option maxHeartbeats 400000 in
/-- Supply the layer at one ultrafilter for each issued schedule, with
all companions and the original rate family. -/
def GuardedExperiment (systems : MarkedWires.Systems) (width : ℝ) (R₀ t₀ : ℕ)
    (ha : r.Affine) : Prop :=
  ∀ q : Selected (prices₀).data, ∀ sel, (design ha q.costs z₀).plan.Selected sel →
    ∀ u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule,
    ∀ M : ∀ i, (prices₀).modesAt q u₀ i, (∀ i, (prices₀).Issued q u₀ i (M i)) →
    ∃ (l₀ : ℕ) (L₀ : Ultrafilter ℕ), L₀.toFilter ≤ atTop ∧
    ∀ (y : PhysicalLayer u₀ N l₀), y.L = L₀ → y.rates = rates.rates →
      (∀ i, Companion Y (y.V i)) →
      GuardedLayer design₀ origin φ₀ q u₀ M y pB issue orders systems width R₀ t₀

set_option maxHeartbeats 400000 in
/-- Add the edge comparison to the common test before choosing a
retained slope. On passing to the original paired tests, both the
selected mode and all its lower modes are still ready. -/
theorem GuardedExperiment.panels
    (g : GuardedExperiment design₀ origin φ₀ pB issue orders rates systems width R₀ t₀ ha) :
    PanelExperiment design₀ origin φ₀ pB issue orders rates systems width R₀ t₀ ha := by
  intro q sel hs u₀ M issued
  obtain ⟨l₀, L₀, hL, pick⟩ := g q sel hs u₀ M issued
  refine ⟨l₀, L₀, hL, ?_⟩
  intro y hyl hyr companions
  obtain ⟨E₀, A₀, common, arc, hE, hA, hc, harc, use⟩ := pick y hyl hyr companions
  refine ⟨E₀, A₀, y.withEdges common, arc, hE, hA,
    fun a s h n hn => y.withEdges_eventually (hc a s h n hn), harc, ?_⟩
  intro s hs hse a ha hae v slope hr
  obtain ⟨a₀, c₀, ha₀, R, T, len, M₀, depth, limit, panels⟩ := use s hs hse a ha hae v hr
  refine ⟨a₀, c₀, ha₀, R, T, len, M₀, depth, limit, ?_⟩
  intro scalar P A paired valid extra big tour allow pos costs
  exact panels A
    (paired.mono fun _ h => PairedAt.withoutEdges (prices₀) q u₀ M y common arc h)
    valid extra big tour (paired.mono fun _ h => h.2.2.2.1.2) allow pos costs

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
