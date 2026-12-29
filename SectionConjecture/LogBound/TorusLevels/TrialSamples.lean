import SectionConjecture.LogBound.TorusLevels.TrialGrid
import SectionConjecture.LogBound.PriceChange.GridSamples
import SectionConjecture.LogBound.PriceChange.ScheduledWindows
import SectionConjecture.LogBound.PriceChange.CutbackBanks

/-!
# Both complex trial comparisons on a live packet

Trchoice 371–425 and trmean 190–222. Use the retained outcomes of
the issued menu and their prescribed phases. At each successful sample
one scheduled bank works for all the strikes, signs and orders.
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
  {sl : l.Multiple} {D : sl.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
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
local instance trialSamplesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance trialSamplesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance trialSamplesArena : Arena.Facts := Arena.Facts.holds

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}
  {n j : ℕ}

open PricePlan OperandLetters OperandSheets OperandCosts PricePlan.Placements
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}
    (v : a.Framed E₁ lifts i hi P d Y)

variable {ns ds : ℕ} [NeZero ns] [NeZero ds]
    {A : a.plan.ProgramPlacements P hi (a.calendar i hi)
      ((v.frame.table lifts).prescription.instructions v.delay) ns ds}
    (q : A.Priced) {η : ℝ} (hη : 0 < η)
    (room : a.plan.ScoreRoom ((v.frame.table lifts).prescription.instructions v.delay) η)
    (cost : Prices a.plan i z₀ ((v.frame.table lifts).prescription.instructions v.delay).limit)

open Volume Flags RecoveredTables Prescribed.Strikes PricePlan.WindowPrograms
attribute [local instance] PricePlan.WindowPrograms.finite

variable {N : ℕ} {ε : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (a.plan.params i P) Y N}
  {s₀ : v.issue.programs.rows.Strikes j ε} {hr : v.issue.programs.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (v.issue.programs.rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : v.issue.programs.rows.start j ≤ n,
    ∀ z, Success cloud (v.issue.programs.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (cell : (s₀.menu hr hsel hok hsq hf).Cell)
  {L₀ : Request (2 * f.π.a) d → v.issue.programs.alts j → ℕ}
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice BoundaryCosts PriceChange
open SeedEstimates.ArchSlice MarkedArray.Installation
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance trialSky : InterpolationSystem := recovery.sky
local instance trialRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds
attribute [local instance] WindowErrors.Arch.nonzero

variable {Z : Type} {H : Z → Type} [∀ z, Fintype (H z)]
    {κ μ J α G₀ : ℝ} {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
    {Γ : Type} [Fintype Γ] [Nonempty Γ] {mult : Request (2 * f.π.a) d → LogBound.Test → ℕ+}
    {sam : ThermalSamples.Sample κ u.cloud (sel ∘ u.index) T} [sam.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
    {ι : ∀ z, H z → Type} [∀ z b, Finite (ι z b)]
    {e : Request (2 * f.π.a) d → LogBound.Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (mult ν j) → Z}
    {V : MarkedArray sam ι z₀ μ J α e G₀ M entry} {X : Γ → ℝ} {ξ : ℝ}

    (s : MarkedArray.Installation V (ν, k₀) j (a.plan.params i P).privateDim
      (L₀ ν (s₀.alt ν k₀)) X (η / 4) ξ)
    {Y₁ K : Type} [Fintype Y₁] [Field K] [NumberField K]
    (route : ChartRoute V (ν, k₀) Y₁ K ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (hn : 0 < L₀ ν (s₀.alt ν k₀))
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal κ j)

local notation "book₀" => Entries.programs (Framed.issue v)
local notation "params₀" => PricePlan.params (PreparedPlan.plan a) i P
local notation "day₀" l:max => sel (u.index l)
local notation "perm₀" => Equiv.refl (Fin (L₀ ν (s₀.alt ν k₀)))
local notation "grid₀" => gridSource s perm₀ hn he p hη

set_option maxHeartbeats 400000 in
/-- Read the scheduled units at the original phase and compare the
reduced bank with the fixed main bank. No strike or direction enters
these hypotheses. -/
def Framed.TrialInputs : Prop :=
  ∀ᶠ l in u.cloud, ∀ hl : l ∈ cell.S,
    let y := s₀.alt ν k₀
    let h : (book₀).start j ≤ day₀ l := (cell.live hl).2.choose
    let z := sample (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u l j₀
    let x := P.atArch w.w d params₀ z
    T l = decode _ x.1.2.2 ∧ x.2 = s.z ∧
    s.AtChartSlots route x.1.1.2 x.1.2.1 ∧ s.ChartReadsAt route l ∧
    s.design = ((v.frame.table lifts).prescription.instructions v.delay).design (day₀ l) j ν y k₀ ∧
    ∃ (steps : ∀ b, s.Scheduled l b K route.p) (last : GrowthBudget K route.p),
      let units₀ := s.scheduledUnits steps
      (∀ b, (steps b).Reads (route.port x.1.2.1 s.z x.1.1.2)) ∧
      (s.chartBanks route l units₀ perm₀ last).Fits sam.c.large (day₀ l) j
        (a.plan.cutoff + fixedMargin κ η j / (units sam.c.large (day₀ l) j).R) a.plan.env ∧
      HEq (s.cutbackBanks route l units₀ perm₀ last) (A.main (day₀ l) j h ν y k₀ z.1.1.2.1)

set_option maxHeartbeats 400000 in
/-- The source inputs for the two aligned comparisons, with the
same short programs for all strikes of the given test. -/
def Framed.TrialSources : Prop :=
  ∀ strike : (s₀.mesh ν k₀).mesh.Q,
    let run := PassiveWindows.programs (grid₀).a perm₀
    WindowPrice.Samples u.cloud (fun f => (run f).forward) (PeriodBounds.signal κ j * strike)
      (fun l => (trial cell ν k₀ L₀ true strike l).source) ∧
    WindowPrice.Samples u.cloud (fun f => (run f).backward) (PeriodBounds.signal κ j * strike)
      (fun l => (trial cell ν k₀ L₀ false strike l).source)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Supply both complex signs for the same cell of the original menu. -/
theorem Framed.trial_sources
    (scale : (r.round.k i : ℝ) = κ)
    (issued : v.operands = q.fixedPairs hη room cost)
    (stable : ∀ᶠ l in u.cloud, v.issue.programs.len (day₀ l) j = L₀)
    (inputs : v.TrialInputs (A := A) cell ν k₀ s route) :
    v.TrialSources hη cell ν k₀ s hn he := by
  subst κ
  intro strike
  have bound := a.plan.strike_bound P (s₀.presc ν k₀ true strike).strike
  refine s.grid_samples (c := params₀) (ρ := P.Label) (E := a.plan.env)
    perm₀ hn he p hη route bound (fun dir => trial cell ν k₀ L₀ dir strike) ?_
  filter_upwards [inputs, show ∀ᶠ l in u.cloud, l ∈ cell.S from cell.mem, stable] with l h hl eq
  obtain ⟨ht, hz, slots, reads, design, steps, last, hsteps, paid, bank⟩ := h hl
  let z := sample (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u l j₀
  let x := P.atArch w.w d params₀ z
  let weight := (book₀).weight (day₀ l) j ν (s₀.alt ν k₀) k₀
  refine ⟨x, s.scheduledUnits steps, last, paid, a.plan.allowance, weight, ?_, ?_⟩
  · exact v.on_trial q hη room cost cell ν k₀ hl issued eq
      (D₀ := s.design) (A₀ := s.chartBanks route l (s.scheduledUnits steps) perm₀ last)
      (s.cutbackPrice route l last)
      paid design bank strike
  · exact s.scheduled_windows perm₀ hn he l x route steps last paid p
      (fixedMargin_pos hη (P.two w.w) j) a.plan.allowance weight bound reads ht hz slots hsteps

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
