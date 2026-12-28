import SectionConjecture.LogBound.PriceChange.ScheduledBanks
import SectionConjecture.LogBound.PriceChange.MarkedSchedule

/-!
# The ordinary terminal schedule of an installation

Pojunction 146–164 and trmean 81–88. For the estimate on `J_e` there is
one pure logarithm step for each independent torus coordinate and one step
for the shared ramp. The at most two final steps for `D` lie outside this
schedule (`lem:fixD`). An auxiliary separated point has the same frame and
mode count, so it adds no step. The schedule therefore has exactly
`extra + 1` steps with `extra` the number of coordinates
(`OrdinarySchedule.extra_eq`).

The tags, the raw gates, the axes and the codes are fixed before the day. The
installed gate of every marking is the ordered product of its tagged gates
(`OrdinarySchedule.gate_eq`). On each day the actual path and schedule are read
from the vertices of that day by `Schedule.ofSteps`, and they carry the same tags
(`OrdinarySchedule.path_gate`). That is the field `gate` of `Installation.Scheduled`.

The builder of the installation sets `extra := Fintype.card shape.Q` and
`gate := fun j => Schedule.gate a.c orders r _ (raw j) tags`. Then both facts hold
by `rfl` and by the choice of `pure`.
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

local instance ordinaryScheduleSky : InterpolationSystem := recovery.sky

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

local notation "mode₀" => Safe.post (transportModes a.c s.orders r 0)
local notation "width₀" l:max => Calendar.width s.orders r (τ l)

/-- **The ordinary terminal schedule** of the installation (pojunction 155–164). One shape
for all markings. The steps are numbered as in `Schedule.ofSteps`, newest first. The step
at `ramp` is the shared ramp on the axis `rampAxis`. The other `extra` steps are the pure
logarithm steps, one for each coordinate of the shape, in the order `pure`. The tags and
codes are common to all markings; the raw gates belong to each marking's own terminal
page. The installed gate of each marking is the ordered product of the tagged raw gates,
with exactly `extra + 1` gates. -/
structure OrdinarySchedule where
  /-- The shape of the torus coordinates. -/
  shape : Polylogarithm.Shape
  /-- The order of the roots at the vertices. -/
  order : ℕ
  [positive : NeZero order]
  /-- The position of the shared ramp among the steps. -/
  ramp : Fin (s.extra + 1)
  /-- The axis of the shared ramp. -/
  rampAxis : shape.Q
  /-- One pure logarithm step for each coordinate. -/
  pure : Fin s.extra ≃ shape.Q
  /-- The code of each step. -/
  code : Fin (s.extra + 1) → shape.Code
  /-- The tags of the physical gates. -/
  tag : Type
  /-- The tag of each step. -/
  tags : Fin (s.extra + 1) → tag
  /-- The raw gate of each tag on the terminal page of each marking. -/
  raw : ∀ j, tag → (mode₀ ◇ s.terminalPage j ⇝ mode₀ ◇ s.terminalPage j)
  /-- The installed gate is the ordered product of the tagged gates. -/
  gate_eq : ∀ j, s.gate j = Schedule.gate a.c s.orders r (s.terminalPage j) (raw j) tags

namespace OrdinarySchedule

attribute [instance] OrdinarySchedule.positive

variable {s} (p : s.OrdinarySchedule)

/-- The number of fresh mode registers is the number of coordinates. -/
theorem extra_eq : s.extra = Fintype.card p.shape.Q := by
  simpa using Fintype.card_congr p.pure

/-- The axis of each step: the ramp axis at `ramp`, and the pure steps elsewhere. -/
def axes : Fin (s.extra + 1) → p.shape.Q :=
  Fin.insertNth (α := fun _ => p.shape.Q) p.ramp p.rampAxis fun t => p.pure t

/-- The ramp step is on the ramp axis. -/
theorem axes_ramp : p.axes p.ramp = p.rampAxis :=
  Fin.insertNth_apply_same _ _ _

/-- The other steps run once through all coordinates. -/
theorem axes_succAbove (t : Fin s.extra) : p.axes (p.ramp.succAbove t) = p.pure t :=
  Fin.insertNth_apply_succAbove _ _ _ _

/-- The actual path and schedule of one day, read from the vertices of that day at the
width of its calendar, with the fixed axes, codes and tags. -/
def path (l : ℕ) {μ : AbsoluteValue ℂ ℝ} (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t)) :
    Σ q : Ordered μ (z (Fin.last (s.extra + 1))) (z 0), Schedule p.tag (width₀ l) q s.extra :=
  Schedule.ofSteps (width₀ l) z p.axes p.code h p.tags

/-- On every day the installed gate of each marking is the ordered product along the
schedule of that day. This is the field `gate` of `Installation.Scheduled`. -/
theorem path_gate (l : ℕ) {μ : AbsoluteValue ℂ ℝ}
    (z : Fin (s.extra + 2) → Vertex p.shape p.order)
    (h : ∀ t, Schedule.Admissible μ (z t.succ) (z t.castSucc) (p.axes t) (p.code t))
    (j : Fin (count Γ m i)) :
    s.gate j = Schedule.gate a.c s.orders r (s.terminalPage j) (p.raw j)
      (p.path l z h).2.tags := by
  rw [path, Schedule.ofSteps_tags]
  exact p.gate_eq j

end OrdinarySchedule

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
