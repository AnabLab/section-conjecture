import SectionConjecture.LogBound.TorusLevels.NominatedSeats
import SectionConjecture.LogBound.TorusLevels.OrderCondition


/-!
# Assemble the five issued orders under one layout

Trchoice 407–421 and trsync 100–131. Keep the precise charges, axes
and branch names on the original number of marks. The only reindexing
at a reading is the equality supplied by the layout.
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
local instance readingKitLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance readingKitDigit : Digit := ⟨2, Nat.prime_two⟩
local instance readingKitArena : Arena.Facts := Arena.Facts.holds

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

local instance readingKitInterpolation : InterpolationSystem := recovery.sky
local instance readingKitRecentering : GlobalRecentering := GlobalRecentering.holds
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

local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

set_option quotPrecheck false in
local notation "base₀" i:max => (retained u₀ i).basePoint (thin u₀ i) (result u₀ i)
set_option quotPrecheck false in
local notation "original" i:max => design₀.common (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres
set_option quotPrecheck false in
local notation "source₀" i:max => origin (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres

namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

set_option quotPrecheck false in
local notation "level₀" i:max => ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
local notation "PlanAt" => ReadingPlan design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) pB chosen

local notation "sameOrder" => Follows design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) pB chosen

set_option quotPrecheck false in
local notation "date₀" i:max => (thin u₀ i ∘ (result u₀ i).index)
local notation "seats₀" => OriginalSeats design₀ φ₀ q u₀ M y book mode refineAtIndex
  raw v (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)
  radius left right D₁

local notation "phases₀" => ChartPhases design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
  (entry := entry) (η := η) (J := J) (δ := δ) (Bc := Bc) (pB := pB)

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ t, MarkedCharts.SeedFrames (hall t)}
  {levels : ∀ i, Request (2 * f.π.a) d → (design₀.lists (u₀.depth (i + 2))).plan.Active → Sd → ℕ}

open PreparedPlan.DirectCommon

set_option quotPrecheck false in
local notation "seat₀" i:max =>
  Seat systems (fr.arc.band ((Register.schedule u₀ r.round).scale i)) (2 * f.π.a) d

local notation "order₀" => RegisteredOrder design₀ φ₀ q u₀ M y book mode refineAtIndex
  raw v (entry := entry) (η := η) pB chosen

local notation "rows₀" => Layout (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
set_option quotPrecheck false in
local notation "branch₀" i:max ν:max j:max =>
  issuedBranch (base₀ i).2.2.1 ((chosen i).orders ν j) (chosen i).depths (level₀ i) (v.σ i)

private theorem cast_reading {k J α : ℝ} {m n : ℕ}
    (o : ReadingOrder k J α m) (h : n = m) :
    HEq (o.atCount h) o := by
  subst n
  rfl

open HodgeBounds.FourierGates

private def by_test {α : Type*} (x : Test) (left : x = .H → α) (right : x ≠ .H → α)
    (Q : Test → α → Sort*) (l : ∀ h, Q x (left h)) (r : ∀ h, Q x (right h)) :
    Q x (if h : x = .H then left h else right h) := by
  split
  · exact l (by assumption)
  · exact r (by assumption)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Data already paid on a single order. All assertions use the original
ordinal, even if another ordinal carries an identical program. -/
structure OrderPrice {k J α : ℝ} {N : ℕ} (r : ReadingOrder k J α N)
    (height : ℝ) (ordinary : ℕ) (branch : PrescribedBranch ℂ)
    (label : vT.Z × sF.Z) where
  page : r.1.η = height
  bills : DayBills r.2.1 pB
  bill : bills.bill = label
  dimension : ∀ l, branch.d = (r.2.1 l).data.moving.ℓ.d
  axes : ∀ l t b, let x := r.2.1 l
    r.2.2.S (x.chart.wire t ((x.data.moving.r t).axis b)) = branch.S b
  passive : ∀ l t (b : (r.2.1 l).data.moving.Passive t),
    let u := (r.2.1 l).chart.wire t b.val
    (r.2.2.slot u).val < ordinary

set_option maxHeartbeats 400000 in
/-- Reindex all five readings together. Each bill, passive slot, and
axis equality uses the same cast at the original ordinal. -/
def plan_at_orders {Q A : Type} {k₁ J₁ α₁ η₁ : ℝ}
    {marks orig : Q → A → ℕ} {pattern : (Q → A) → Prop}
    (σ₁ : qbar →+* ℂ) (roles : Q → Test → PriceChange.RoleSlots.Orders)
    (depths : PriceChange.RoleSlots.Depths) (power : ℝ) (ordinary : ℕ)
    (labels : Q → Test → vT.Z × sF.Z) {alt : Q → A}
    (layout : pattern alt)
    (count : ∀ ν, marks ν (alt ν) = orig ν (alt ν))
    (orders : ∀ ν : Q, Test → ReadingOrder k₁ J₁ α₁ (orig ν (alt ν)))
    (paid : ∀ ν j, OrderPrice pB (orders ν j) η₁ ordinary
      (issuedBranch σ₁ (roles ν j) depths k₁ power) (labels ν j)) :
    OrderData k₁ J₁ α₁ η₁ marks pattern σ₁ roles depths power ordinary pB labels where
  alt := alt
  layout := layout
  form ν j := (orders ν j).1
  page ν j := (paid ν j).page
  occ ν j := ((orders ν j).atCount (count ν)).2.1
  route ν j := ((orders ν j).atCount (count ν)).2.2
  bills ν j := {
    bill := (paid ν j).bills.bill
    moving_bill := fun l => (paid ν j).bills.moving_bill (Fin.cast (count ν) l)
    scalar_bill := fun l => (paid ν j).bills.scalar_bill (Fin.cast (count ν) l)
    probes := fun l => (paid ν j).bills.probes (Fin.cast (count ν) l) }
  bill ν j := (paid ν j).bill
  branch ν j l := (paid ν j).dimension (Fin.cast (count ν) l)
  axis ν j l := (paid ν j).axes (Fin.cast (count ν) l)
  passive ν j l := (paid ν j).passive (Fin.cast (count ν) l)

set_option maxHeartbeats 400000 in
/-- Select both sides at the very same alternative and label. The
ordinary orders are carried by their issued entries and the arc by
its registered order. Neither side depends on a selected pair. -/
theorem register_orders
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (orders : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    {i : ℕ} {alt : RQ → (design₀.lists (u₀.depth (i + 2))).plan.Active}
    (layout : rows₀ i alt)
    (count : ∀ ν, ((keys i).marks 0 ν (alt ν) : ℕ) = (original i).table.marks 0 ν (alt ν))
    (ordinary : ∀ ν j hj, let e := (entries i).reading ν (alt ν) j hj (base₀ i).2.1
      OrderPrice pB (⟨e.form, e.occ, e.route⟩ :
        ReadingOrder (level₀ i) J acc ((original i).table.marks 0 ν (alt ν)))
        (η i) (retained u₀ i).params.ordinary (branch₀ i ν j) ((chosen i).bill ν j))
    (arc : ∀ ν, OrderPrice pB (orders i ν (alt ν) (base₀ i).2.1).issued
      (η i) (retained u₀ i).params.ordinary (branch₀ i ν .H) ((chosen i).bill ν .H))
    (seats : ∀ ν (h : ((keys i).marks 0 ν (alt ν) : ℕ) =
        Fintype.card (fr.Γ i) * (n i ν (decide (Test.H = .H)) : ℕ)) l,
      let z := Plant.index (fr.Γ i) (n i ν (decide (Test.H = .H))) (Fin.cast h l)
      (chosen i).arc ν .H z.1 z.2 =
        (orders i ν (alt ν) (base₀ i).2.1).seat (Fin.cast (count ν) l)) :
    ∃ p : PlanAt i, p.alt = alt ∧ order₀ entries p ∧
      RegisteredArc design₀ φ₀ q u₀ M y book mode refineAtIndex
        raw v (entry := entry) (η := η) pB chosen orders p := by
  let issue (ν : RQ) (j : Test) :
      ReadingOrder (level₀ i) J acc ((original i).table.marks 0 ν (alt ν)) :=
    if hj : j = .H then (orders i ν (alt ν) (base₀ i).2.1).issued else
      let e := (entries i).reading ν (alt ν) j hj (base₀ i).2.1
      ⟨e.form, e.occ, e.route⟩
  have paid (ν : RQ) (j : Test) : OrderPrice pB (issue ν j) (η i)
      (retained u₀ i).params.ordinary (branch₀ i ν j) ((chosen i).bill ν j) := by
    refine by_test j (fun _ => (orders i ν (alt ν) (base₀ i).2.1).issued)
      (fun hj =>
        let e := (entries i).reading ν (alt ν) j hj (base₀ i).2.1
        (⟨e.form, e.occ, e.route⟩ : ReadingOrder (level₀ i) J acc _))
      (fun t r => OrderPrice pB r (η i) (retained u₀ i).params.ordinary
        (branch₀ i ν t) ((chosen i).bill ν t)) ?_ (ordinary ν j)
    intro hj
    subst j
    exact arc ν
  let p : PlanAt i := plan_at_orders pB (base₀ i).2.2.1 (chosen i).orders
    (chosen i).depths (v.σ i) (retained u₀ i).params.ordinary (chosen i).bill
    (orig := fun ν a => (original i).table.marks 0 ν a) (alt := alt) layout count issue paid
  refine ⟨p, rfl, ?_, ?_⟩
  · intro ν j hj
    refine ⟨count ν, (cast_reading (issue ν j) (count ν)).trans ?_⟩
    exact heq_of_eq (dite_eq_right hj)
  · intro ν
    refine ⟨count ν, (cast_reading (issue ν .H) (count ν)).trans ?_, seats ν⟩
    exact heq_of_eq (dite_eq_left rfl)

local notation "scale₀" => Flags.Survey.Schedule.scale (Register.schedule u₀ r.round)
local notation "slope₀" => (fun j => (v.σ j : ℝ))
local notation "bothSlots" => AtSlots design₀ φ₀ q u₀ y (width := width) v radius left right chosen

set_option maxHeartbeats 400000 in
/-- Trwindow 92–122 and trrank 293–360. Apply the simultaneous original
products to every address of the day. The two ingress maps must use the
central views of this frame, even when a lift has several marked seats. -/
theorem slots_of_nominated
    (nom : y.NominatedFrame (Z := systems) fr radius width slope₀ R₀ left right)
    (ordinary : OrdinaryData D₁ δ Bc) (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (gr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand systems.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ slope₀)
    (views : ∀ᶠ i in y.L.toFilter, ∀ ν j x b,
      ((chosen i).common ν j x b).R.central = fr.common.view (scale₀ i) ∧
      ((chosen i).arc ν j x b).R.central = fr.arc.view (scale₀ i)) :
    ∀ᶠ i in y.L.toFilter, NearSplit v D₁ radius left right δ Bc i ∧ bothSlots i := by
  filter_upwards [nom.near_original (q := v) ordinary hh gr, views] with i hi hv
  refine ⟨hi.1, ?_⟩
  intro ν j x b
  exact hi.2 x ((chosen i).common ν j x b) ((chosen i).arc ν j x b)
    (hv ν j x b).1 (hv ν j x b).2

/-- The marks of the selected register come from precisely this table. -/
theorem original_count (i : ℕ) (ν : RQ)
    (a : (design₀.lists (u₀.depth (i + 2))).plan.Active) :
    ((keys i).marks 0 ν a : ℕ) = (original i).table.marks 0 ν a := rfl

private theorem data_at_count {k J α : ℝ} {m n : ℕ}
    (a : ReadingOrder k J α m) (b : ReadingOrder k J α n)
    (e : m = n) (same : HEq a b) (l : Fin m) :
    (a.2.1 l).data = (b.2.1 (Fin.cast e l)).data := by
  subst n
  cases eq_of_heq same
  rfl

local notation "count₀" i:max ν:max a:max =>
  original_count design₀ φ₀ q u₀ M book i ν a

set_option maxHeartbeats 400000 in
/-- Trchoice 407–421 and trsync 100–131. Prices and formats are read at
the original ordinal on the issued entries and on the H order. This
predicate precedes the choice of a plan, phases and successful replicas. -/
def PricedOrdersAt
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (orders : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    (i : ℕ) : Prop :=
  ∃ alt : RQ → (design₀.lists (u₀.depth (i + 2))).plan.Active,
    rows₀ i alt ∧
    (∀ ν j hj, let e := (entries i).reading ν (alt ν) j hj (base₀ i).2.1
      Nonempty (OrderPrice pB (⟨e.form, e.occ, e.route⟩ :
        ReadingOrder (level₀ i) J acc ((original i).table.marks 0 ν (alt ν)))
        (η i) (retained u₀ i).params.ordinary (branch₀ i ν j) ((chosen i).bill ν j)) ∧
      ∀ l, let z := raw i ν (alt ν) j l
        let x := e.occ (Fin.cast (count₀ i ν (alt ν)) l)
        x.data.B = A₁ z ∧ HEq x.data.ι (ι z)) ∧
    (∀ ν, let o := orders i ν (alt ν) (base₀ i).2.1
      Nonempty (OrderPrice pB o.issued (η i) (retained u₀ i).params.ordinary
        (branch₀ i ν .H) ((chosen i).bill ν .H)) ∧
      ∀ l, let z := raw i ν (alt ν) .H l
        let x := o.issued.2.1 (Fin.cast (count₀ i ν (alt ν)) l)
        x.data.B = A₁ z ∧ HEq x.data.ι (ι z)) ∧
    (∀ ν (e : ((keys i).marks 0 ν (alt ν) : ℕ) =
        Fintype.card (fr.Γ i) * (n i ν (decide (Test.H = .H)) : ℕ)) l,
      let z := Plant.index (fr.Γ i) (n i ν (decide (Test.H = .H))) (Fin.cast e l)
      (chosen i).arc ν .H z.1 z.2 =
        (orders i ν (alt ν) (base₀ i).2.1).seat (Fin.cast (count₀ i ν (alt ν)) l)) ∧
    (original i).CommonOnTail (source₀ i).actual (source₀ i).offsets ∧
    ∀ᶠ m in atTop, (result u₀ i).success m →
      (original i).ObservedCosts (source₀ i).actual m (base₀ i).2.1 alt
        (result u₀ i).cloud (date₀ i)

local notation "priced₀" => PricedOrdersAt design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (entry := entry) (η := η) pB chosen

omit [∀ j, Fintype (A₁ j)] [∀ j b, Finite (ι j b)] in
set_option maxHeartbeats 400000 in
/-- At one retained index use the registered orders for all five tests.
The day filter already comes with the thermal sample. The two format
comparisons use the same equality of counts as the seat comparison. -/
theorem paid_of_priced_orders
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (orders : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    {i : ℕ} (priced : priced₀ entries orders i)
    (near : NearSplit v D₁ radius left right δ Bc i)
    (full : bothSlots i) :
    ∃ p : PlanAt i, PaidOrder design₀ origin φ₀ q u₀ M y book mode refineAtIndex
      raw v (ι := ι) (entry := entry) (η := η) pB radius left right chosen entries (D₁ := D₁)
      (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
        chosen entries (IssuedArcReadings design₀ φ₀ q u₀ M y book mode refineAtIndex
          raw v (entry := entry) (η := η) (pB := pB) orders)) p := by
  obtain ⟨alt, layout, ordinary, arc, seats, common, costs⟩ := priced
  obtain ⟨p, rfl, issued, registered⟩ :=
    register_orders design₀ φ₀ q u₀ M y book mode refineAtIndex raw v pB chosen
      entries orders layout (fun ν => count₀ i ν (alt ν))
      (fun ν j hj => Classical.choice (ordinary ν j hj).1)
      (fun ν => Classical.choice (arc ν).1) seats
  have days : Tendsto (date₀ i) (result u₀ i).cloud atTop := by
    have free := (y.V i).c.free
    rw [(y.V i).filter] at free
    exact free
  refine ⟨p, paid_of_registered design₀ origin φ₀ q u₀ M y book mode refineAtIndex
    raw v pB radius left right chosen entries orders p issued registered
    common days costs near full ?_⟩
  intro ν j l
  by_cases hj : j = .H
  · subst j
    let a := (orders i ν (p.alt ν) (base₀ i).2.1).issued
    have hd : (p.occ ν .H l).data = (a.2.1 (Fin.cast (count₀ i ν (p.alt ν)) l)).data :=
      data_at_count ⟨p.form ν .H, p.occ ν .H, p.route ν .H⟩ a
        (count₀ i ν (p.alt ν)) (registered ν).choose_spec.1 l
    rw [hd]
    exact (arc ν).2 l
  · let e := (entries i).reading ν (p.alt ν) j hj (base₀ i).2.1
    have hd : (p.occ ν j l).data = (e.occ (Fin.cast (count₀ i ν (p.alt ν)) l)).data :=
      data_at_count ⟨p.form ν j, p.occ ν j, p.route ν j⟩ ⟨e.form, e.occ, e.route⟩
        (count₀ i ν (p.alt ν)) (issued ν j hj).2 l
    rw [hd]
    exact (ordinary ν j hj).2 l

omit [∀ j, Fintype (A₁ j)] [∀ j b, Finite (ι j b)] in
set_option maxHeartbeats 400000 in
/-- Trchoice 407–421 and trsync 100–131. The paid-order field of the daily
panel on one nominated frame. The ordinary and arc original products are
selected on the same retained set as the charges and original formats. -/
theorem paid_of_nominated
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (orders : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    (nom : y.NominatedFrame (Z := systems) fr radius width slope₀ R₀ left right)
    (ordinary : OrdinaryData D₁ δ Bc) (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (gr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand systems.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ slope₀)
    (views : ∀ᶠ i in y.L.toFilter, ∀ ν j x b,
      ((chosen i).common ν j x b).R.central = fr.common.view (scale₀ i) ∧
      ((chosen i).arc ν j x b).R.central = fr.arc.view (scale₀ i))
    (prices : ∀ᶠ i in y.L.toFilter, priced₀ entries orders i) :
    ∀ᶠ i in y.L.toFilter, ∃ p : PlanAt i,
      PaidOrder design₀ origin φ₀ q u₀ M y book mode refineAtIndex
        raw v (ι := ι) (entry := entry) (η := η) pB radius left right chosen entries (D₁ := D₁)
        (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
          chosen entries (IssuedArcReadings design₀ φ₀ q u₀ M y book mode refineAtIndex
            raw v (entry := entry) (η := η) (pB := pB) orders)) p := by
  have slots := slots_of_nominated design₀ φ₀ q u₀ y v radius left right chosen
    nom ordinary hh gr views
  filter_upwards [slots, prices] with i hi hprice
  exact paid_of_priced_orders design₀ origin φ₀ q u₀ M y book mode refineAtIndex
    raw v pB radius left right chosen entries orders hprice hi.1 hi.2

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
