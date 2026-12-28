import SectionConjecture.LogBound.TorusLevels.MainGrid
import SectionConjecture.LogBound.TorusLevels.TrialSamples
import SectionConjecture.LogBound.LeafLinks.Private

/-!
# The complex source on a pair of directly issued banks

Trsync 100–164 and trchoice 371–425. The equality of the main
unstruck block uses the chosen terminal units. The internal H bank
plays no role here. The same assigned steps serve all strikes.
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
local instance directSourcesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance directSourcesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance directSourcesArena : Arena.Facts := Arena.Facts.holds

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

variable {η : ℝ} (hη : 0 < η)
    (room : a.plan.ScoreRoom ((v.frame.table lifts).prescription.instructions v.delay) η)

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

local instance bankInstallSky : InterpolationSystem := recovery.sky
local instance bankInstallRecentering : GlobalRecentering := GlobalRecentering.holds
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

attribute [local irreducible] Scales.Band.alternatives Scales.Band.fractions

include room in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Both original signed sources on the issued grid. -/
theorem Framed.direct_sources
    (scale : (r.round.k i : ℝ) = κ)
    (issued : ∀ n, v.operands.margin n j = fixedMargin κ η j)
    (stable : ∀ᶠ l in u.cloud, v.issue.programs.len (day₀ l) j = L₀)
    (thermal : ∀ l, T l = decode _ (u.sample l).1)
    (angle : s.z = Planning.angle
      (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u j₀)
    (slots : s.AtChartSlots route u.phase.1.2.2.1 u.phase.1.1)
    (design : s.design = ((v.frame.table lifts).five ν (s₀.alt ν k₀)).reading k₀)
    (ht : s.p.T ≤ a.plan.env.F)
    (hd : 8 * s.dimension + 2 ≤ a.plan.env.F)
    {R₀ : ℝ} (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ a.plan.env.F)
    (terminal : ∀ᶠ l in u.cloud, ∀ hl : l ∈ cell.S,
      let y := s₀.alt ν k₀
      let h : (book₀).start j ≤ day₀ l := (cell.live hl).2.choose
      ∃ (steps : ∀ b, s.Scheduled l b K route.p) (last : GrowthBudget K route.p),
        let units₀ := s.scheduledUnits steps
        (∀ b, (steps b).Reads (route.port u.phase.1.1 s.z u.phase.1.2.2.1)) ∧
        VolumeComparison.tick (day₀ l) * (5 * last.pit route.S) ≤ PeriodBounds.signal κ j * R₀ ∧
        (∀ b, last.Carries (units₀ b)) ∧
        ∃ paid : (s.cutbackBanks route l units₀ perm₀ last).Fits sam.c.large (day₀ l) j
          (a.plan.cutoff + fixedMargin κ η j / (units sam.c.large (day₀ l) j).R) a.plan.env,
          HEq (v.operands.main (day₀ l) j h ν y k₀ u.phase.1.2.1).block (paid.price false).block) :
    v.TrialSources hη cell ν k₀ s hn he := by
  subst κ
  have bound : (s.p.design s.pick).pair.scoreBound + (a.plan.cutoff + η / 4) ≤ a.plan.env.F := by
    rw [← s.design_eq, design]
    exact room 0 j ν (s₀.alt ν k₀) k₀
  have letters : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ a.plan.env.F := by
    obtain ⟨l, run, hl⟩ := (terminal.and (show ∀ᶠ l in u.cloud, l ∈ cell.S from cell.mem)).exists
    obtain ⟨_, _, _, _, _, reduced, _⟩ := run hl
    rw [← s.design_eq]
    exact reduced.letters
  have fit := s.chart_fits route perm₀ hn letters ht bound hd allow
  intro strike
  have hstrike := a.plan.strike_bound P (s₀.presc ν k₀ true strike).strike
  refine s.grid_samples (c := params₀) (ρ := P.Label) (E := a.plan.env)
    perm₀ hn he p hη route hstrike (fun dir => trial cell ν k₀ L₀ dir strike) ?_
  filter_upwards [s.chartBlocks_eval route slots.fixed, fit, terminal,
    show ∀ᶠ l in u.cloud, l ∈ cell.S from cell.mem, stable] with l reads hfit run hl eq
  obtain ⟨steps, last, hsteps, pit, carries, reduced, bank⟩ := run hl
  let z := sample (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u l j₀
  let x := P.atArch w.w d params₀ z
  let weight := (book₀).weight (day₀ l) j ν (s₀.alt ν k₀) k₀
  have hz : x.2 = s.z := (LeafLinks.sample_angle
    (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u l j₀).trans angle.symm
  have paid : (s.chartBanks route l (s.scheduledUnits steps) perm₀ last).Fits
      sam.c.large (day₀ l) j (a.plan.cutoff + fixedMargin (r.round.k i) η j /
        (units sam.c.large (day₀ l) j).R) a.plan.env := by
    rw [fixedMargin_units (η := η) sam.c.large (day₀ l) j]
    exact hfit _ last pit carries
  refine ⟨x, s.scheduledUnits steps, last, paid, a.plan.allowance, weight, ?_, ?_⟩
  · intro dir f
    let k := s₀.presc ν k₀ dir strike
    have heq := v.main_grid hη (cell.live hl).2.choose k z.1.1.2.1
      (D₀ := s.design) (A₀ := s.chartBanks route l (s.scheduledUnits steps) perm₀ last)
      (s.cutbackPrice route l last) paid ⟨issued _, reduced, bank⟩
      (congrFun (congrFun eq ν) (s₀.alt ν k₀)) x
    have h := trial_source cell ν k₀ hl eq dir strike f
    exact ⟨h.1.trans (heq false f), h.2.trans (heq true f)⟩
  · exact s.scheduled_windows perm₀ hn he l x route steps last paid p
      (fixedMargin_pos hη (P.two w.w) j) a.plan.allowance weight hstrike reads
      (thermal l) hz slots hsteps

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
