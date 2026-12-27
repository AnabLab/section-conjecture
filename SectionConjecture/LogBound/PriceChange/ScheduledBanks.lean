import SectionConjecture.LogBound.PriceChange.TerminalModes
import SectionConjecture.LogBound.PriceChange.ChartInputs
import SectionConjecture.LogBound.PriceChange.TerminalPrice

/-!
# Scheduled terminal actions in the installed chart

Trchoice 61–88, trmean 190–222 and Proof-PrescribedRows §§3–4.
Compute each terminal unit on the actual scalar page, keeping the
single ramp order through the other steps. The common port is fixed
by the chart angles before choosing a price or rounding the rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open BoundaryCosts.Physical Seating Arena SeedCompilation Transport Adapter
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith Flags.PhaseTests
open Plant.Readings (count)
open scoped Alphabet Classical Grid

local instance scheduleSky : InterpolationSystem := recovery.sky

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open WindowErrors Volume OperandTests
open CostedLists PriceRows MarkedCatalogue FullRows OperandSheets ArchOutput
open ScalarSteps TerminalBudget PadicSchanuel TorusCovariance

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}


/-- The scalar page with the clock of the sampled chart. -/
abbrev terminalPage (j : Fin (count Γ m i)) : ThermalReg a.c.pod.W.thermalScale :=
  (s.group.v j).Y.post

local notation "mode₀" => Safe.post (transportModes a.c s.orders r 0)
local notation "width₀" l:max => Calendar.width s.orders r (τ l)

/-- The raw arithmetic actions and the corresponding physical steps
for one marking. The action is certified on the selected day, but
its price and unit precede the choice of an evaluation port. -/
structure Scheduled (l : ℕ) (j : Fin (count Γ m i))
    (K : Type) [Field K] [NumberField K] (depth : Y → ℕ+) where
  shape : Polylogarithm.Shape
  order : ℕ
  [positive : NeZero order]
  place : AbsoluteValue ℂ ℝ
  start : Vertex shape order
  stop : Vertex shape order
  path : Ordered place start stop
  action : GL shape.Wire (ZMod order) →* Equiv.Perm (s.terminalPage j (τ l))
  tag : Type
  plan : Schedule tag (width₀ l) path s.extra
  arc : Bool
  raw : tag → (mode₀ ◇ s.terminalPage j ⇝ mode₀ ◇ s.terminalPage j)
  gate : s.gate j = Schedule.gate a.c s.orders r (s.terminalPage j) raw plan.tags
  marked : Schedule.Marked a.c s.orders r (τ l) (s.terminalPage j) action raw arc plan
  parts : TerminalBudget.Path.Parts (s.terminalPage j (τ l)) K depth path

namespace Scheduled

attribute [local instance] Scheduled.positive

variable {s} {l : ℕ} {j : Fin (count Γ m i)} {depth : Y → ℕ+}

/-- Compilation in exactly the layout on which the last gate acts. -/
def piece (d₀ : s.Scheduled l j K depth) : Piece K depth ((s.H.post ◇ s.terminalPage j) (τ l)) :=
  Schedule.terminal a.c s.orders r (τ l) (s.terminalPage j) d₀.action d₀.plan d₀.parts

/-- Single-step readings on the original labels, at the same port. -/
abbrev Reads (d₀ : s.Scheduled l j K depth) (p : Port Y K .arch) : Prop :=
  TerminalBudget.Path.Steps d₀.action p d₀.arc d₀.path d₀.parts

/-- One ramp, with arbitrary regular steps on either side. -/
def OneRamp (d₀ : s.Scheduled l j K depth) [DecidableEq Y] (x y : Y) : Prop :=
  ∃ (t : GrowthBudget K depth) (left right : List (GrowthBudget K depth)),
    TerminalBudget.Path.costs d₀.path d₀.parts = left ++ t :: right ∧
    t.m = axes depth x y (1 + 3 * width₀ l) ∧ ∀ u ∈ left ++ right, u.m = 0

omit [Fintype Y] in
/-- The register permutation adds no poles to the ordered cost. -/
theorem poles (d₀ : s.Scheduled l j K depth) [DecidableEq Y] {x y : Y} (h : d₀.OneRamp x y) :
    d₀.piece.cost.m = axes depth x y (1 + 3 * width₀ l) := by
  obtain ⟨t, left, right, h₁, h₂, h₃⟩ := h
  exact TerminalBudget.Path.one_ramp d₀.action d₀.path d₀.parts h₁ h₂ h₃

/-- Read the complete gate from the original marked steps. -/
theorem paid (d₀ : s.Scheduled l j K depth) {p : Port Y K .arch} (h : d₀.Reads p) :
    d₀.piece.Reads p ((s.gate j).mat (τ l)) := by
  rw [d₀.gate]
  exact Schedule.terminal_reads a.c s.orders r (τ l) (s.terminalPage j)
    d₀.action d₀.raw d₀.plan d₀.marked d₀.parts h

end Scheduled

variable {l : ℕ} {depth : Y → ℕ+}

/-- Actual last units at every marking, before replication over the windows. -/
def scheduledUnits (d₀ : ∀ j, s.Scheduled l j K depth) : s.Terminal Y K l :=
  fun j => (d₀ j).piece.unit

/-- The individual costs before taking the common supremum. -/
def scheduledCosts (d₀ : ∀ j, s.Scheduled l j K depth) (j : Fin (count Γ m i)) :
    GrowthBudget K depth :=
  (d₀ j).piece.cost

/-- Both hypotheses of the bank evaluation at the marking, and
the pointwise payment used for the budget supremum. -/
theorem scheduled_at (d₀ : ∀ j, s.Scheduled l j K depth) (j : Fin (count Γ m i))
    {p : Port Y K .arch} (h : (d₀ j).Reads p) :
    (s.scheduledCosts d₀ j).Carries (s.scheduledUnits d₀ j) ∧
      AbsoluteGate p.σ p.z (s.scheduledUnits d₀ j) ∧
      (s.gate j).mat (τ l) = p.evalM (s.scheduledUnits d₀ j).val :=
  let h₀ := (d₀ j).paid h
  ⟨h₀.paid, h₀.abs, h₀.eval.symm⟩

variable {N' : ℕ} (perm : Fin N' ≃ Fin N)

set_option maxHeartbeats 400000 in
/-- A single retained event for all the marked schedules. The port
depends only on the prescribed angles, so it can be used to pay
the bank before the rounded grid is formed. -/
theorem scheduled_banks [DecidableEq Y] (b : ChartRoute v i Y K (o + n))
    {E : Envelope} {M₀ δ : ℝ} (hn : 0 < N')
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + δ / PeriodBounds.signal k r) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (x y : Y) (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ +
      60 * (b.S x + b.S y) / k ^ 9 ≤ E.F)
    {σ : qbar →+* ℂ} {z : UnitAddTorus (Fin o)} (slots : s.AtChartSlots b σ z) :
    ∀ᶠ l in U, s.ChartReadsAt b l ∧
      ∀ d₀ : ∀ j, s.Scheduled l j K b.p,
        (∀ j, (d₀ j).OneRamp x y) → (∀ j, (d₀ j).Reads (b.port z s.z σ)) →
        (s.chartBanks b l (s.scheduledUnits d₀) perm (Finset.univ.sup (s.scheduledCosts d₀))).Fits
          a.c.large (τ l) r (M₀ + δ / (units a.c.large (τ l) r).R) E := by
  filter_upwards [s.ramp_readings b perm (M₀ := M₀) (δ := δ) hn hl ht hm hD x y allow slots.fixed]
    with l h
  refine ⟨h.1, fun d₀ hr hp => h.2 (s.scheduledUnits d₀) (s.scheduledCosts d₀) ?_ ?_⟩
  · exact fun j => (s.scheduled_at d₀ j (hp j)).1
  · exact fun j => ((d₀ j).poles (hr j)).le

section Grid

open LeafGates SignedSamples RowLaws InternalSheets

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {c : Parameters} (s : Installation v i r c.privateDim N X β ξ)
    {ρ : Type} (l : ℕ) (x : PriceRows.Arch c (τ l) ρ)
    {M₀ δ y : ℝ} {E : Envelope} (b : ChartRoute v i Y K (c.ordinary + c.privateDim))
    (d₀ : ∀ j, s.Scheduled l j K b.p)

variable (last : GrowthBudget K b.p)
    (paid : (s.chartBanks b l (s.scheduledUnits d₀) perm last).Fits a.c.large (τ l) r
      (M₀ + δ / (units a.c.large (τ l) r).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M₀)
    (f : Fin N')

local notation "mark₀" => Prod.fst (s.order (perm f))
local notation "F₀" => gridRows (c := c) (paid.price false) p₀ hδ C₁ C₂ hy true
local notation "port₀" => issuedPort F₀ x

set_option maxHeartbeats 400000 in
/-- Recover the comparisons of the signed observations after
rounding, from the single-step readings at the same chart port. -/
theorem scheduled_comparisons (reads : s.ChartReadsAt b l)
    (hp : T l = (palette F₀ x).1.2)
    (hx : x.2 = s.z) (hslot : s.AtChartSlots b x.1.1.2 x.1.2.1)
    (steps : (d₀ mark₀).Reads (b.port x.1.2.1 s.z x.1.1.2)) :
    ((s.group.v mark₀).F.W.bell (s.day l mark₀) =
      ⟨(units a.c.large (τ l) r).lam, (palette F₀ x).1.2, .east⟩) ∧
    (s.chartBlocks b l (s.scheduledUnits d₀) mark₀).ReadAt port₀ (s.gate mark₀) := by
  have eq := s.chart_issued b perm l x (s.scheduledUnits d₀) last paid p₀ hδ C₁ C₂ hy true
  rw [hx] at eq
  have h := (s.scheduled_at d₀ mark₀ steps).2
  refine s.chart_comparisons perm l x b (s.scheduledUnits d₀) last paid p₀ hδ C₁ C₂ hy f
    reads hp hx hslot ?_ ?_
  · rw [eq]
    exact h.1
  · rw [eq]
    exact h.2

end Grid

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
