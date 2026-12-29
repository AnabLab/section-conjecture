import SectionConjecture.LogBound.TorusLevels.HPick
import SectionConjecture.LogBound.TorusLevels.IssuedEntries
import SectionConjecture.LogBound.TorusLevels.RetainedCloud

/-!
# One reading of both issued lists at the selected packet

Trchoice 407–416 and trsync 100–131. Read the selected request on the
same day as its planted sample. The two window tests use that day's
alternatives and all its original program equalities.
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
local instance pickedTrialLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance pickedTrialDigit : Digit := ⟨2, Nat.prime_two⟩
local instance pickedTrialArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

/-- The extended ledger for one order, after descent to the joint spread
(trmark 188–211). The index includes the whole composite for every moving
code. Its frame is the one on the final hall, including the level torsors
chosen there. The level used by the registered design is the price ceiling
at the arithmetic stage, shared by the requests on that packet. -/
structure CompositeSeeds where
  Sd : Type
  hall : Sd → MarkedSystems.Hall
  frames : ∀ t, MarkedCharts.SeedFrames (hall t)
  top : ℕ → ℕ

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable (c : a.DirectCommon U₁ lifts i hi P d)

open SeedEstimates.ArchSlice

/-- The composite registration of one common packet. `IssuedEntries.registered`
records the full `TicketTable.Over` equality at every ordinary occurrence,
including the assigned code's descended frame and level. The price reservation
and extension are kept with that same family of entries. -/
structure CompositePacket (seeds : CompositeSeeds) (κ J α : ℝ) where
  reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ j : Test, j ≠ .H →
    P.Label → EntryPrograms κ J α → Prop
  entries : c.IssuedEntries κ J α seeds.frames (fun _ _ _ => seeds.top i) reserved

/-- Price the banks observed on a successful replica. The cost comparison
can use the physical reset bank before the cast back to the issued bank. -/
def ObservedCosts
    (actual : ∀ n j ν y τ, τ ≠ LogBound.Test.H → P.Label →
      Banks (c.table.design n j ν y τ) (c.counts.len n j ν y)
        ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (j : ℕ) (lab : P.Label) (alt : Request (2 * f.π.a) d → a.plan.Active)
    (cloud : Filter ℕ) (raw : ℕ → ℕ) : Prop :=
  ∀ (ν : Request (2 * f.π.a) d) (τ : LogBound.Test) (hτ : τ ≠ .H),
      ∀ᶠ l₁ in cloud,
        let n := raw l₁
        let y := alt ν
        ∃ (D' : Design) (h' o' : ℕ) (A : Banks D' h' o'),
          D' = c.table.design n j ν y τ ∧ h' = c.counts.len n j ν y ∧
          o' = (a.plan.params i P).ordinary + (a.plan.params i P).privateDim ∧
          HEq A (actual n j ν y τ hτ lab) ∧
          A.Fits (P.two w₁.w) n j (a.plan.cutoff +
            Placements.fixedMargin (r.round.k i) c.η j / (units (P.two w₁.w) n j).R) a.plan.env

end DirectCommon
end PreparedPlan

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

variable (book : ∀ i, (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)).Receipt q u₀ i (M i))
  (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (design₀.lists (u₀.depth (i + 2))).plan.extra)
  {Z : Type}

local notation "keys" => termsAt (prices₀) (tables₀) q u₀ M book
local notation "placed" => Indexed (prices₀) (tables₀) q u₀ M book α σ mode refineAtIndex
open scoped Classical

variable (raw : Tags (design₀.direct.framed.issue.priced L hv place pair he
    (design₀.direct.framed.issue.toMatching φ₀)) (design₀.direct.framed.issue.registers φ₀)
    q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
open scoped Grid Alphabet

local instance pickedDayInterpolation : InterpolationSystem := recovery.sky
local instance pickedDayRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

local notation "Day" =>
  IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)

local notation "rows" => Layout (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The extended spread supplies entries before selection (trchoice
394–421). Each displayed packet has the actual bank of the design.
The argument κ allows the same arithmetic scale to be written as the
square on the retained list, using `RowAssembly.Lists.scale`. -/
structure CompositeIssue (seeds : CompositeSeeds) (J δ Bc : ℝ) where
  packet : ∀ j i hi hw P Ce, ∀ κ : ℝ, κ = (r.round.k i : ℝ) →
    (design₀.common j i hi hw P Ce).CompositePacket seeds κ J
      (Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
        (5 * Request.count (2 * f.π.a) d))
  bank : ∀ j i hi hw P Ce κ hk,
    (origin j i hi hw P Ce).actual = (packet j i hi hw P Ce κ hk).entries.actual

set_option maxHeartbeats 400000 in
/-- Project the issue-time data to precisely the packet retained in the price list. -/
abbrev atIssue {seeds : CompositeSeeds} (issue : CompositeIssue design₀ origin seeds J δ Bc)
    (i : ℕ) :=
  issue.packet (u₀.depth (i + 2))
    (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
    (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres
    ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
    (congrArg (fun m : ℕ => (m : ℝ)) (RowAssembly.Lists.scale u₀ i)).symm

set_option quotPrecheck false in
local notation "base₀" i:max => (retained u₀ i).basePoint (thin u₀ i) (result u₀ i)
namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

set_option quotPrecheck false in
local notation "level₀" i:max => ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "branch₀" i:max ν:max j:max =>
  issuedBranch (base₀ i).2.2.1 ((chosen i).orders ν j) (chosen i).depths (level₀ i) (v.σ i)

open OAI.Analysis.Harmonic

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The orders before inserting phases. The two depths of every wire are those of
the recorded branch, and a passive wire uses a slot in the original base point.
The last condition concerns only passive wires. The private axes need no slot there. -/
structure OrderData {Q A : Type} (k₁ J₁ α₁ η₁ : ℝ)
    (m : Q → A → ℕ) (pattern : (Q → A) → Prop)
    (σ' : qbar →+* ℂ) (orders : Q → Test → PriceChange.RoleSlots.Orders)
    (depths : PriceChange.RoleSlots.Depths) (power : ℝ) (ordinary : ℕ)
    {v₁ : SeedEstimates.TourFormats} {s₁ : SeedEstimates.ScalarFormats}
    {t d : ℕ} {band : Scales.Band} {δ Bc L : ℝ} {hp : 0 < δ} {hb : 0 ≤ Bc}
    {cap : v₁.Reservation t d band hp hb L}
    (invoice : SeedEstimates.TourFormats.ScalarBills cap s₁)
    (labels : Q → Test → v₁.Z × s₁.Z) where
  alt : Q → A
  layout : pattern alt
  form : Q → Test → OccurrenceFormat
  page : ∀ ν j, (form ν j).η = η₁
  occ : ∀ ν j, Fin (m ν (alt ν)) → (form ν j).Entry k₁ J₁ α₁
  route : ∀ ν j, DayRoute (form ν j) (occ ν j)
  bills : ∀ ν j, DayBills (occ ν j) invoice
  bill : ∀ ν j, (bills ν j).bill = labels ν j
  branch : ∀ ν j l, (issuedBranch σ' (orders ν j) depths k₁ power).d =
    (occ ν j l).data.moving.ℓ.d
  axis : ∀ ν j l t b, let x := occ ν j l
    (route ν j).S (x.chart.wire t ((x.data.moving.r t).axis b)) =
      (issuedBranch σ' (orders ν j) depths k₁ power).S b
  passive : ∀ ν j l t (b : (occ ν j l).data.moving.Passive t),
    let u := (occ ν j l).chart.wire t b.val
    ((route ν j).slot u).val < ordinary

/-- Specialize the orders to the issued counts and the marked root of this sample. -/
abbrev ReadingPlan (i : ℕ) :=
  OrderData (level₀ i) J acc (η i) (fun ν a => (keys i).marks 0 ν a) (rows i)
    (base₀ i).2.2.1 (chosen i).orders (chosen i).depths (v.σ i)
    (retained u₀ i).params.ordinary pB (chosen i).bill

local notation "PlanAt" => ReadingPlan design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) pB chosen

set_option maxHeartbeats 400000 in
/-- Compare the whole order at once, keeping the occurrence, the chart and
the numbering of every repeated wire. -/
def Follows {i : ℕ} (p : PlanAt i) (s : Day i) : Prop :=
  s.alt = p.alt ∧
  ∀ ν j, HEq (⟨s.form ν j, s.occ ν j, s.route ν j⟩ :
    Σ F : OccurrenceFormat, Σ x : Fin ((keys i).marks 0 ν (s.alt ν)) →
      F.Entry (level₀ i) J acc, DayRoute F x)
    (⟨p.form ν j, p.occ ν j, p.route ν j⟩ :
    Σ F : OccurrenceFormat, Σ x : Fin ((keys i).marks 0 ν (p.alt ν)) →
      F.Entry (level₀ i) J acc, DayRoute F x)

local notation "sameOrder" => Follows design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) pB chosen

local notation "passive₀" => PassiveAt design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)

/-- All five tests use a single chart phase at repeated wires, including
the axes. This is the version needed for the normalized H reading too. -/
def ChartPhases {i : ℕ} (s : Day i) : Prop :=
  ∀ ν j l t z, (s.read ν j l).phase t z =
    (s.read ν j l).ψ ((s.occ ν j l).chart.wire t z)

local notation "phases₀" => ChartPhases design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)

set_option maxHeartbeats 400000 in
/-- Read the chart at the physical base point, simultaneously on the two lists
(trmark 189–220, trsync 36–47). For each chart coordinate with an ordinary slot
use its shift times the prescribed power of that slot. Use the identity elsewhere.
Pull the depth and this single phase function back along the actual chart of each
occurrence, using `axis` on the two axes. Build `IssuedDay` with these `ReadAt`
records and the plan's own occurrences, orders, and invoices. The result feeds
`day_of_plan` before the pairs or any successful replica are selected. -/
theorem read_plan {i : ℕ} (p : PlanAt i) :
    ∃ s : Day i, sameOrder p s ∧ (∀ ν j, (s.bills ν j).bill = (chosen i).bill ν j) ∧
      s.orders = (chosen i).orders ∧ s.depths = (chosen i).depths ∧ passive₀ s ∧ phases₀ s := by
  let phase (ν : RQ) (j : Test) (x : (p.form ν j).Y) : Circle :=
    let r₁ := p.route ν j
    if h : (r₁.slot x).val < (retained u₀ i).params.ordinary then
      r₁.shift x * (((base₀ i).1 ⟨(r₁.slot x).val, h⟩).toCircle ^ (r₁.wind x : ℕ))
    else 1
  let read (ν : RQ) (j : Test) (l : Fin ((keys i).marks 0 ν (p.alt ν))) :
      ReadAt (p.occ ν j l) (branch₀ i ν j) (p.route ν j).S :=
    { hd := p.branch ν j l
      W := fun t => (p.route ν j).S ∘ (p.occ ν j l).chart.wire t
      hW := p.axis ν j l
      phase := fun t => phase ν j ∘ (p.occ ν j l).chart.wire t
      ψ := phase ν j
      hS := fun _ => rfl
      hψ := fun _ _ _ => rfl }
  let s : Day i :=
    { alt := p.alt
      layout := p.layout
      orders := (chosen i).orders
      depths := (chosen i).depths
      form := p.form
      page := p.page
      occ := p.occ
      route := p.route
      read := read
      bills := p.bills }
  refine ⟨s, ⟨rfl, fun _ _ => HEq.rfl⟩, p.bill, rfl, rfl, ?_, fun _ _ _ _ _ => rfl⟩
  intro ν j l t b
  let x := (p.occ ν j l).chart.wire t b.val
  have hx : ((p.route ν j).slot x).val < (retained u₀ i).params.ordinary := p.passive ν j l t b
  refine ⟨⟨_, hx⟩, rfl, ?_⟩
  change _ = phase ν j x
  simp only [phase, dite_eq_left hx]
  rfl

local notation "address" => slot (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ

private theorem read_data {k J α : ℝ} {m n : ℕ}
    {a : Σ F : OccurrenceFormat, Σ x : Fin m → F.Entry k J α, DayRoute F x}
    {b : Σ F : OccurrenceFormat, Σ x : Fin n → F.Entry k J α, DayRoute F x}
    (e : m = n) (h : HEq a b) (l : Fin m) :
    (a.2.1 l).data = (b.2.1 (Fin.cast e l)).data := by
  subst n
  cases eq_of_heq h
  rfl

private theorem raw_cast {A : Type} {m : A → ℕ} (f : ∀ a, Fin (m a) → Z)
    {a b : A} (e : a = b) (l : Fin (m a)) :
    f a l = f b (Fin.cast (congrArg m e) l) := by
  subst b
  rfl

omit [∀ j, Fintype (A₁ j)] [∀ j b, Finite (ι j b)] in
set_option maxHeartbeats 400000 in
/-- Transport the tag at the given ordinal, including all the dependent
coordinate types, to the slot of the same reading order. -/
theorem format_of_plan {i : ℕ} (p : PlanAt i) (s : Day i)
    (reading : sameOrder p s)
    (format : ∀ ν j l, let z := raw i ν (p.alt ν) j l
      (p.occ ν j l).data.B = A₁ z ∧ HEq (p.occ ν j l).data.ι (ι z)) :
    ∀ ν j x b,
      let l := (address s.layout.choose ν j 0).symm (x, b)
      let z := raw i ν (s.alt ν) j l
      (s.occ ν j l).data.B = A₁ z ∧ HEq (s.occ ν j l).data.ι (ι z) := by
  intro ν j x b l z
  let marks := fun a => ((keys i).marks 0 ν a : ℕ)
  have ha := congrFun reading.1 ν
  let l' := Fin.cast (congrArg marks ha) l
  have hd : (s.occ ν j l).data = (p.occ ν j l').data :=
    read_data (congrArg marks ha) (reading.2 ν j) l
  have ht : z = raw i ν (p.alt ν) j l' :=
    raw_cast (m := marks) (fun a => raw i ν a j) ha l
  rw [hd, ht]
  exact format ν j l'

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
