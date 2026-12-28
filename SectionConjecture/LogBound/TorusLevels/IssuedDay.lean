import SectionConjecture.LogBound.TorusLevels.IssuedSlots
import SectionConjecture.LogBound.PriceChange.IssuedRead
import SectionConjecture.LogBound.PriceChange.ResetEntry
import SectionConjecture.LogBound.SeedEstimates.ScalarBills
import SectionConjecture.LogBound.PriceChange.ScheduledBranch

/-!
# The issued day and the ordinary slot pairs

Trchoice 348–425 and trsync 100–131 (#3672, comment 8144291432). The sample's array at a
retained index `i` is built once, before the replica label `m`. Everything that is fixed at `i`
before any slot pair is collected in `IssuedDay i`: the alternative and its layout at
`I = q.lists.index (u₀.index (i+2)) (u₀.depth (i+2))`, one common order per request and
test, the depths of the schedule, and the issued occurrence of every slot. The embedding is
the full `z.2.2.1` of the base point `z` at `i`, and the receipt is `book i`. The branch of a
reading order is `issuedBranch`: the moving branch of its order at the marked root, read at
that embedding (oai-miner #491650, review 8150441822). It is the same for every
lift and mark; sheet, passive data and phase stay in the indexed readings.

* `Paired.ReadsEntry`: one pair reads a bundled issued occurrence. Only the bundles are
  compared, so the index types of the array and of the occurrence may be given separately.
  `ReadsEntry.readsIssued` recovers `Paired.ReadsIssued` (#4646).
* `IssuedDay`, `IssuedRead` (the `good` predicate of `JointReading.moving`).
* `ordinary_pick`: the goal for the four ordinary tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace SeedEstimates.ArchSlice

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance issuedDaySky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance issuedDayRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds
open Groups Puiseux FullRows LeafGates ArchOutput OperandSheets CostedLists PriceRows

variable {e : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {k η J ε G : ℝ} {M : ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

/-- **The format of the issued occurrences of one reading order**: the page and day
parameters of `ResetEntry`, with the chart type `Y` and the field `L` that all
occurrences of this reading order share. -/
structure OccurrenceFormat where
  η : ℝ
  n : ℕ
  M : Reg ℕ
  day : ℕ
  m : Menu
  m' : Menu
  R : Type
  r : R → List ℝ
  Y : Type
  [fin : Fintype Y]
  L : Type
  [field : Field L]
  [number : NumberField L]

attribute [instance] OccurrenceFormat.fin OccurrenceFormat.field OccurrenceFormat.number

/-- An issued occurrence of this format, with all of its data: the programs, the digits,
the layout, the chart, both axes, the terminal unit and the reset. -/
abbrev OccurrenceFormat.Entry (F : OccurrenceFormat) (k J α : ℝ) :=
  ResetEntry k J α F.η F.n F.M F.day F.m F.m' F.r F.Y F.L

/-- **The reading data of one occurrence** at the branch `ℓ'`: the new depth and phase
of every wire, with the depths given by the chart depths `S` of its reading order
(`Moving.reread`, `Chart.reread`). The bills, the chart route and the bank of the day refer
to this same re-read wire. -/
structure ReadAt {F : OccurrenceFormat} {k J α : ℝ} (x : F.Entry k J α)
    (ℓ' : PrescribedBranch ℂ) (S : F.Y → ℝ) where
  hd : ℓ'.d = x.data.moving.ℓ.d
  W : ∀ j, (x.data.moving.r j).A → ℝ
  hW : ∀ j b, W j ((x.data.moving.r j).axis b) = ℓ'.S b
  phase : ∀ j, (x.data.moving.r j).A → Circle
  ψ : F.Y → Circle
  hS : ∀ j, S ∘ x.chart.wire j = W j
  hψ : ∀ j z, z ∉ Set.range (x.data.moving.r j).axis → ψ (x.chart.wire j z) = phase j z

/-- The re-read programs of the occurrence, as a bundle. -/
def ReadAt.programs {F : OccurrenceFormat} {k J α : ℝ} {x : F.Entry k J α}
    {ℓ' : PrescribedBranch ℂ} {S : F.Y → ℝ} (ρ : ReadAt x ℓ' S) (σ' : qbar →+* ℂ) :
    EntryPrograms k J α :=
  entryPrograms (x.data.moving.reread ℓ' σ' ρ.hd ρ.W ρ.hW ρ.phase).moving
    ((x.data.moving.reread ℓ' σ' ρ.hd ρ.W ρ.hW ρ.phase).scalar x.data.scalar)

/-- **The re-read chart of an occurrence**, with the same reading data `ρ` as its
programs (`Chart.reread`): the chart `q l` of the issued `ChartRoute`. -/
def ReadAt.chart {F : OccurrenceFormat} {k J α : ℝ} {x : F.Entry k J α}
    {ℓ' : PrescribedBranch ℂ} {S : F.Y → ℝ} (ρ : ReadAt x ℓ' S) (σ' : qbar →+* ℂ) :
    (x.data.moving.reread ℓ' σ' ρ.hd ρ.W ρ.hW ρ.phase).moving.Chart F.Y :=
  x.chart.reread S ρ.ψ ρ.hS ρ.hψ

/-- **The joint chart route of one reading order**, without the array: one number field
with its embedding covering all programs, one order and one depth function on `Y`, both
axes, and the slot, wind and shift of the issued bank. The charts of the route are the
re-read issued charts, with depths `S` (`ChartRoute`, `ChartRoute.lean`). -/
structure DayRoute (F : OccurrenceFormat) {k J α : ℝ} {A : Type} (x : A → F.Entry k J α) where
  K : Type
  [field : Field K]
  [number : NumberField K]
  φ : K →+* qbar
  p : F.Y → ℕ+
  S : F.Y → ℝ
  depth : ∀ y, 0 < S y
  x₀ : F.Y
  y₀ : F.Y
  o : ℕ
  slot : F.Y ↪ Fin o
  wind : F.Y → ℕ+
  shift : F.Y → Circle
  he : ∀ a, p = (x a).chart.e
  hx : ∀ a, (x a).chart.axis false = x₀
  he' : ∀ a, p ∘ (x a).axes = (x a).data.scalar.ℓ.e
  hd' : ∀ a, S ∘ (x a).axes = (x a).data.scalar.ℓ.S
  hy : ∀ a, (x a).axes false = y₀
  covers : ∀ a, (x a).data.Over φ

attribute [instance] DayRoute.field DayRoute.number

/-- **One bill pair for a reading order** (V2), shared by all of its issued occurrences:
the moving and scalar programs use the two invoices of the pair, with probes `t ≤ 0`. These
are the hypotheses of `ScalarBills.Pays`; the re-read keeps budgets and probes. -/
structure DayBills {F : OccurrenceFormat} {k J α : ℝ} {A : Type} (x : A → F.Entry k J α)
    {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
    {R : v.Reservation h d b hδ hB L} {s : ScalarFormats} (p : TourFormats.ScalarBills R s) where
  bill : v.Z × s.Z
  moving_bill : ∀ a, (x a).data.moving.budget.invoice.recipe = (R.bill bill.1).invoice.recipe ∧
    (x a).data.moving.budget.invoice.budget ≤ (R.bill bill.1).invoice.budget
  scalar_bill : ∀ a, (x a).data.scalar.budget.invoice.recipe = (p.bill bill.2).invoice.recipe ∧
    (x a).data.scalar.budget.invoice.budget ≤ (p.bill bill.2).invoice.budget
  probes : ∀ a, (x a).data.moving.t ≤ 0 ∧ (x a).data.scalar.t ≤ 0

/-- **The pair reads a bundled issued occurrence** `o` at the branch `ℓ'` and the
embedding `σ'`. The bundle of the pair is the bundle of the reread occurrence: the same
ticket, wires and resets read at `ℓ'` and `σ'`, and the issued scalar program with the
embedding `σ'`. -/
def Paired.ReadsEntry (v : Paired a ι I w η J ε e G M) (o : EntryPrograms k J ε)
    (ζ₀ : qbar) (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) : Prop :=
  ℓ'.ζ = σ' ζ₀ ∧
  ∃ (hd : ℓ'.d = o.moving.ℓ.d) (W : ∀ j, (o.moving.r j).A → ℝ)
    (hW : ∀ j b, W j ((o.moving.r j).axis b) = ℓ'.S b) (phase : ∀ j, (o.moving.r j).A → Circle),
    entryPrograms v.moving v.scalar =
      entryPrograms (o.moving.reread ℓ' σ' hd W hW phase).moving
        ((o.moving.reread ℓ' σ' hd W hW phase).scalar o.scalar)

/-- On an occurrence with the index types of the pair, `ReadsEntry` is `ReadsIssued`. -/
theorem Paired.ReadsEntry.readsIssued {v : Paired a ι I w η J ε e G M}
    {p₀ : Moving ι k J ε} {η₀ : ℝ} {s₀ : Program k η₀ J ε} {ζ₀ : qbar}
    {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ}
    (h : v.ReadsEntry (entryPrograms p₀ s₀) ζ₀ ℓ' σ') : v.ReadsIssued p₀ s₀ ζ₀ ℓ' σ' := by
  obtain ⟨hζ, hd, W, hW, phase, he⟩ := h
  refine ⟨hζ, hd, W, hW, phase, ?_⟩
  unfold entryPrograms at he
  injection he with _ _ _ hp hη hs
  exact ⟨hp, hη, hs⟩

/-- With the reading data of the day, the bundle equality gives `ReadsEntry`. -/
theorem Paired.ReadsEntry.of_readAt {v : Paired a ι I w η J ε e G M} {F : OccurrenceFormat}
    {x : F.Entry k J ε} {ζ₀ : qbar} {ℓ' : PrescribedBranch ℂ} {σ' : qbar →+* ℂ} {S : F.Y → ℝ}
    (ρ : ReadAt x ℓ' S) (hζ : ℓ'.ζ = σ' ζ₀)
    (h : entryPrograms v.moving v.scalar = ρ.programs σ') :
    v.ReadsEntry x.data ζ₀ ℓ' σ' :=
  ⟨hζ, ρ.hd, ρ.W, ρ.hW, ρ.phase, h⟩

/-- **The issued branch of one reading order** (oai-miner #491650; trchoice 199–207, trsync
36–47): the moving branch of the common order `o`, issued before the lifts, at the marked
root of `o.em` read at `σ'`, with the depths `D` of the schedule and exponent `s`. -/
def issuedBranch (σ' : qbar →+* ℂ) (o : PriceChange.RoleSlots.Orders)
    (D : PriceChange.RoleSlots.Depths) (k s : ℝ) : PrescribedBranch ℂ :=
  PriceChange.RoleSlots.movingBranch o D k s
    ((markedRoot_primitive o.em).map_of_injective σ'.injective)

/-- The root of the issued branch is the prescribed generator read at `σ'`: the `hζ` of
`ReadsEntry.of_readAt` with `ζ₀ := markedRoot o.em`. -/
theorem issuedBranch_zeta (σ' : qbar →+* ℂ) (o : PriceChange.RoleSlots.Orders)
    (D : PriceChange.RoleSlots.Depths) (k s : ℝ) :
    (issuedBranch σ' o D k s).ζ = σ' (markedRoot o.em) := rfl

/-- The depth at the first axis is `k ^ s`: the `power` of `Paired` and of
`M5.paired_on_line`, with `s` the pair exponent. Its bound by `βmax` is `moving_calendar`. -/
theorem issuedBranch_power (σ' : qbar →+* ℂ) (o : PriceChange.RoleSlots.Orders)
    (D : PriceChange.RoleSlots.Depths) (k s : ℝ) :
    (issuedBranch σ' o D k s).S true = k ^ s := rfl

end SeedEstimates.ArchSlice

end
end SectionConjecture.LogBound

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
local instance issuedDayLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issuedDayDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issuedDayArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)
local notation "RQ" => Request (2 * f.π.a) d

variable (q : Selected g.data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame S (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

variable (book : ∀ i, g.Receipt q u₀ i (M i)) {lifts : ℕ+} (hf : Registers.Fibres g tables lifts)
  (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (g.plans (u₀.depth (i + 2))).extra)
  {Z : Type}

local notation "keys" => termsAt g tables q u₀ M book
local notation "placed" => Indexed g tables q u₀ M book α σ mode refineAtIndex
open scoped Classical

variable (raw : Tags g tables q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
  {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀}
  {A₁ : Z → Type} [∀ j, Fintype (A₁ j)] {ι : ∀ j, A₁ j → Type} [∀ j b, Finite (ι j b)]
  {J H₁ : ℝ} {η : ℕ → ℝ} {size : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ i ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) → Z}
  (h : OrdinaryData D₁ δ Bc)

local notation "rows" => Layout g tables q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "address" => slot g tables q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

/-- **What is fixed at a retained index `i` before any slot pair** (trsync 102–115).
The alternative and its layout at the actual list index, one common order per request and
test with the schedule's depths (their branch is `issuedBranch`, at the marked root read at
the full embedding `z.2.2.1` of the base point), and the issued occurrence of every marked
slot. The receipt is `book i`. None of these depends on the replica label or on the lift.

The data of the day are hypotheses for `OrdinaryPick`. Still missing is the witness that the
day is the actual issue (`Admissible`, oai-miner's review 8150441822, points 3–5): the
common design, its issue, `priced` and `registers`, the bank equality with
`ResetEntry.banks`, and the measured point of each lift. Until it is in, `OrdinaryPick` is
**false** as stated, not just harder: a day can carry arbitrary formats and occurrences, and
the sample's `MovingEntry` cannot read them. -/
structure IssuedDay (i : ℕ) where
  alt : RQ → (g.plans (u₀.depth (i + 2))).Active
  layout : rows i alt
  /-- The common order of each reading order, issued before the lifts. -/
  orders : RQ → Test → PriceChange.RoleSlots.Orders
  /-- The depths of the schedule: one `Sm` for the whole day. -/
  depths : PriceChange.RoleSlots.Depths
  /-- The format shared by the occurrences of each reading order. -/
  form : RQ → Test → SeedEstimates.ArchSlice.OccurrenceFormat
  /-- The pages of the occurrences use the calibration parameter `η i` of the pairs, as the
  bank pages `moving.page η (m + 3)` of `PacketEntries` do. The page level and the digit mode
  are not the pair's size `size zz`; the bank equality fixes them. -/
  page : ∀ ν j, (form ν j).η = η i
  /-- The issued occurrence at each marked slot, in the issued numbering. The format tag
  of the slot is a projection of it. -/
  occ : ∀ ν j, Fin ((keys i).marks 0 ν (alt ν)) →
    (form ν j).Entry ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ) J acc
  /-- The joint chart route of each reading order on its issued occurrences (V4). -/
  route : ∀ ν j, SeedEstimates.ArchSlice.DayRoute (form ν j) (occ ν j)
  /-- The reading data of each occurrence, with the depths of its route. -/
  read : ∀ ν j l, SeedEstimates.ArchSlice.ReadAt (occ ν j l)
    (SeedEstimates.ArchSlice.issuedBranch
      ((retained u₀ i).basePoint (thin u₀ i) (result u₀ i)).2.2.1 (orders ν j) depths
      ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ) (v.σ i)) (route ν j).S
  /-- One bill pair for each reading order (V2), shared by all of its occurrences. -/
  bills : ∀ ν j, SeedEstimates.ArchSlice.DayBills (occ ν j) pB

local notation "Day" => IssuedDay g tables q u₀ M y book mode refineAtIndex raw v (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)

open SeedEstimates.ArchSlice in
/-- **The pair at a slot reads the issued occurrence of that slot** at the day's
embedding, at the branch of its request and test, and with the day's reading data of that
occurrence (`ReadsEntry.of_readAt` with `issuedBranch_zeta`). -/
def IssuedRead {i : ℕ} (s : Day i)
    (hs : seedDomain (u := u₀) (z := z₀) i) (ν : RQ) (j : Test) (x : fr.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) (t : MovingEntry ι J H₁ η size entry h i hs ν j x b) :
    Prop :=
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  let l := (address s.layout.choose ν j 0).symm (x, b)
  entryPrograms t.1.moving t.1.scalar =
    (s.read ν j l).programs ((retained u₀ i).basePoint (thin u₀ i) (result u₀ i)).2.2.1

local notation "Reads" => IssuedRead g tables q u₀ M y book mode refineAtIndex raw v h
  (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁) (η := η)
  (size := size) (pB := pB)

/-- An issued day exists from some retained index on. -/
def DayExists : Prop :=
  ∀ᶠ i in y.L.toFilter, Nonempty (Day i)

/-- **Goal: the ordinary slot pairs read the issued programs.** On every issued day, every
slot of the four ordinary tests has a pair of the sample that reads its issued occurrence
(`M5.paired_on_line` or `Paired.of_grades` for the moving half, `Paired.assemble` for `cap`
and `circle`). The day is the same for all slots. False as stated until `IssuedDay` has
its two missing fields (see there); don't build on it before. -/
def OrdinaryPick : Prop :=
  ∀ᶠ i in y.L.toFilter, ∀ (s : Day i)
    (hs : seedDomain (u := u₀) (z := z₀) i) (ν : RQ) (j : Test), j ≠ .H →
    ∀ x b, ∃ t, Reads s hs ν j x b t

/-- The companion for the H test, on the same day as the ordinary tests. -/
def HPick : Prop :=
  ∀ᶠ i in y.L.toFilter, ∀ (s : Day i)
    (hs : seedDomain (u := u₀) (z := z₀) i) (ν : RQ),
    ∀ x b, ∃ t, Reads s hs ν .H x b t

/-- **The sample's array reads the issued programs.** One day at each retained index, the
same for every slot of every test, and the planted pair at every slot reads its issued
occurrence. `JointReading.moving` with `good` given by `IssuedRead` at the chosen day:
`Nonempty` is a proposition, so every slot sees the same day. -/
theorem JointReading.of_issued (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (days : DayExists g tables q u₀ M y book mode refineAtIndex raw v (n := n) (entry := entry)
      (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB))
    (ordinary : OrdinaryPick g tables q u₀ M y book mode refineAtIndex raw v h (ι := ι)
      (J := J) (H₁ := H₁) (η := η) (size := size) (entry := entry) (pB := pB))
    (atH : HPick g tables q u₀ M y book mode refineAtIndex raw v h (ι := ι)
      (J := J) (H₁ := H₁) (η := η) (size := size) (entry := entry) (pB := pB)) :
    ∃ R : JointReading D₁ δ Bc n (fun i _ _ => v.σ i), ∀ i hi,
      ∃ s : Day i,
      ∃ day : MovingDay ι J H₁ η size entry h i,
        R.planted i hi = movingPlant (h := h) (hs := day.inner) (entry := entry) day.pair ∧
        ∀ ν j x b, Reads s day.inner ν j x b (day.pair ν j x b) := by
  let good : ∀ i hs ν j x b, MovingEntry ι J H₁ η size entry h i hs ν j x b → Prop :=
    fun i hs ν j x b t => ∀ hne : Nonempty (Day i), Reads hne.some hs ν j x b t
  have pick : ∀ᶠ i in y.L.toFilter, ∀ hs ν j x b, ∃ t, good i hs ν j x b t := by
    filter_upwards [days, ordinary, atH] with i hd ho hH
    intro hs ν j x b
    by_cases hj : j = .H
    · subst hj
      obtain ⟨t, ht⟩ := hH hd.some hs ν x b
      exact ⟨t, fun _ => ht⟩
    · obtain ⟨t, ht⟩ := ho hd.some hs ν j hj x b
      exact ⟨t, fun _ => ht⟩
  obtain ⟨R, hR⟩ := JointReading.moving good hz pick days
  refine ⟨R, fun i hi => ?_⟩
  obtain ⟨hne, d, hp, hg⟩ := hR i hi
  exact ⟨hne.some, d, hp, fun ν j x b => hg ν j x b hne⟩

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
