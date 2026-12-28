import SectionConjecture.LogBound.TorusLevels.ResetExtension
import SectionConjecture.LogBound.SeedEstimates.ObservedTicket
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets

/-!
# The issue-time entries of the ordinary banks

Trchoice 348–425 and trmean 190–222. Before any event is read, each ordinary bank of a
common choice is compiled from issued reset entries. For each request, alternative,
ordinary test and label there is one family of occurrences at the marks of the table, with
its joint chart route. At each raw day and level there is one extension of these very
occurrences, on the calendar of the plan, whose compiled bank is the actual bank. The
actual banks of `DirectCommon.Origin` are these banks. Each occurrence is registered at issue:
its ticket table on the ledger's frames, its chart and its central sample with the pattern.
-/
set_option autoImplicit false

noncomputable section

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
local instance issuedEntriesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issuedEntriesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issuedEntriesArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric



namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable (c : a.DirectCommon U₁ lifts i hi P d)

open SeedEstimates.ArchSlice

open SeedEstimates.RootedSweep in
/-- **The registration of an issued occurrence** (trmark 189–220, 298–318 and 372–378,
trchoice 348–425). It consists of a ticket table over frame covers of the coordinate types
and three things tied to it:
- the rows of the table are the rows of the moving program, and its frames are the given
  seed frames, along a map `line` of the blocks to the seeds, at the given levels;
- the chart of the occurrence goes through the coordinates of the table, for every repeated
  wire;
- the central sample `centre` is fixed at issue with its pattern, and the moving sample is
  obtained from it by the lifts of the table. -/
structure OccurrenceTicket {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    (frames : ∀ s, MarkedCharts.SeedFrames (hall s)) (levels : Sd → ℕ)
    {F : OccurrenceFormat} {κ J α : ℝ} (x : F.Entry κ J α) where
  [decEq : ∀ b, DecidableEq (x.data.ι b)]
  [fintype : ∀ b, Fintype (x.data.ι b)]
  N : ℕ
  bound : ℕ
  cover : ∀ b, FrameCover (x.data.ι b) N bound
  table : TicketTable cover x.data.moving.p x.data.moving.ℓ x.data.moving.σ
  line : x.data.B → Sd
  onLedger : table.Over frames levels line
  written : x.data.moving.r = table.rows
  onChart : table.OnChart written x.chart
  centre : HodgeBounds.SampleProduct x.data.ι x.data.moving.R x.data.moving.Y
  input : x.data.moving.m =
    SeedEstimates.M5.FrameReset.sample (x.data.moving.binShift table.representative) centre

/-- The calendar of the plan at level `j` for the alternative `y`. -/
abbrev calendarAt (j : ℕ) (y : a.plan.Active) := ((a.calendar i hi) y.1).raw j

/-- **The issued occurrences of one ordinary reading** (trchoice 348–425): the format,
the occurrence at each mark of the table at the scale `κ`, and their joint chart route.
The number of marks is the same at every level, as on an issued day, and the
slots of the route are the ordinary and private coordinates of the bank. -/
structure IssuedReading (κ J α : ℝ) (ν : Request (2 * f.π.a) d) (y : a.plan.Active) where
  form : OccurrenceFormat
  occ : Fin (c.table.marks 0 ν y) → form.Entry κ J α
  route : DayRoute form occ
  marks : ∀ j, (c.table.marks j ν y : ℕ) = c.table.marks 0 ν y
  slots : route.o = (a.plan.params i P).ordinary + (a.plan.params i P).privateDim

/-- **The issue-time entries of the ordinary banks** (trchoice 348–425, trmean 190–222).
For each ordinary reading, one family of issued occurrences. At each raw day `n` from the
start of level `j`, an extension of these occurrences on the calendar of the plan, in the
packet order, whose compiled design is the design of the table, and the actual bank is its
compiled bank. The scale `κ` is the arithmetic scale `r.round.k i` of the plan, given
as an equation so that a day can use its own expression of it. Every occurrence is
registered on the ledger's `frames` at the `levels` of its request and alternative, and its
programs satisfy the reservation `reserved` of its reading, fixed before any field is
chosen (trchoice 6–28 and 394–421). -/
structure IssuedEntries (κ J α : ℝ) {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    (frames : ∀ s, MarkedCharts.SeedFrames (hall s))
    (levels : Request (2 * f.π.a) d → a.plan.Active → Sd → ℕ)
    (reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
      τ ≠ LogBound.Test.H → P.Label → EntryPrograms κ J α → Prop) where
  scale : κ = ((r.round.k i : ℕ) : ℝ)
  actual : ∀ n j ν y τ, τ ≠ LogBound.Test.H → P.Label →
    Banks (c.table.design n j ν y τ) (c.counts.len n j ν y)
      ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)
  reading : ∀ ν y τ, τ ≠ LogBound.Test.H → P.Label → c.IssuedReading κ J α ν y
  registered : ∀ ν y τ (hτ : τ ≠ LogBound.Test.H) ℓ l,
    OccurrenceTicket frames (levels ν y) ((reading ν y τ hτ ℓ).occ l)
  reserve : ∀ ν y τ (hτ : τ ≠ LogBound.Test.H) ℓ l,
    reserved ν y τ hτ ℓ ((reading ν y τ hτ ℓ).occ l).data
  ext : ∀ n j, c.counts.start j ≤ n → ∀ ν y τ (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label),
    ResetExtension (Equiv.refl _) (reading ν y τ hτ ℓ).occ (reading ν y τ hτ ℓ).route j n
      ((calendarAt (hi := hi) j y).window n : ℕ) (fun t => ((calendarAt (hi := hi) j y).size t : ℕ))
      (Plant.Readings.packetOrder (L := c.counts.len n j ν y) rfl ((reading ν y τ hτ ℓ).marks j))
  design : ∀ n j (hn : c.counts.start j ≤ n) ν y τ (hτ : τ ≠ LogBound.Test.H) ℓ,
    PriceChange.pairDesign (ext n j hn ν y τ hτ ℓ).fit (ext n j hn ν y τ hτ ℓ).tree
      (ext n j hn ν y τ hτ ℓ).q (ext n j hn ν y τ hτ ℓ).hc (ext n j hn ν y τ hτ ℓ).K
      (ext n j hn ν y τ hτ ℓ).hz = c.table.design n j ν y τ
  bank : ∀ n j (hn : c.counts.start j ≤ n) ν y τ (hτ : τ ≠ LogBound.Test.H) ℓ,
    HEq (actual n j ν y τ hτ ℓ) (ext n j hn ν y τ hτ ℓ).bank

variable {c} {κ J α : ℝ} {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
  {levels : Request (2 * f.π.a) d → a.plan.Active → Sd → ℕ}
  {reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
    τ ≠ LogBound.Test.H → P.Label → EntryPrograms κ J α → Prop}

/-- The origin of the issued ordinary blocks built from the issued entries. -/
def IssuedEntries.origin (x : c.IssuedEntries κ J α frames levels reserved)
    (offsets : ℕ → Request (2 * f.π.a) d → a.plan.Active → LogBound.Test → P.Label → ℝ × ℝ)
    (hoff : ∀ j ν y τ ℓ, 0 ≤ (offsets j ν y τ ℓ).1 ∧ 0 ≤ (offsets j ν y τ ℓ).2) :
    c.Origin (c.ordinaryOf x.actual offsets hoff) :=
  ⟨x.actual, offsets, hoff, rfl⟩

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
end
