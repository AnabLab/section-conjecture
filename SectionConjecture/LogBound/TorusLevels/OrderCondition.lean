import SectionConjecture.LogBound.TorusLevels.DayAssembly
import SectionConjecture.LogBound.TorusLevels.ArcDay

/-!
# Read the registered orders on one day

Trchoice 407–416 and trsync 100–131. Each ordinary order comes from
its registered extension. Each H order comes with the seat at the
same ordinal. The base point and alternative are common to both.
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
local instance issuedOrderLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issuedOrderDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issuedOrderArena : Arena.Facts := Arena.Facts.holds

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

local instance markedOrderInterpolation : InterpolationSystem := recovery.sky
local instance markedOrderRecentering : GlobalRecentering := GlobalRecentering.holds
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

local notation "k₀" => Scales.Rounded.k (Register.retained u₀ r.round)
local notation "slope₀" => (fun j => (v.σ j : ℝ))
local notation "addr₀" => slot (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ

open JointPlan.Centres

/-- Both readings at the actual address, before selecting a day. These
are the two conclusions of `Framed.original_slot` at a marked lift. -/
def AtSlots (i : ℕ) : Prop :=
  ∀ ν (j : Test) (x : fr.Γ i) (b : Fin (n i ν (decide (j = .H)))),
    let mc := (chosen i).common ν j x b
    let ma := (chosen i).arc ν j x b
    let levels := (systems.shape.format width).levels r.window.lambda₀
    FullLift.Original y.g fr.common levels radius k₀ slope₀ i (fr.mainFlags i x) (left i x)
      mc.marking mc.ω (fr.splitCommon y.g radius k₀ slope₀ width r.window.lambda₀ left i x) ∧
    FullLift.Original y.g fr.arc levels radius k₀ slope₀ i (fr.arcFlags i x) (right i x)
      ma.marking ma.ω (fr.splitArc y.g radius k₀ slope₀ width r.window.lambda₀ right i x)

local notation "bothSlots" => AtSlots design₀ φ₀ q u₀ y (width := width) v radius left right chosen

set_option maxHeartbeats 400000 in
/-- Read the original pair using the selected layout. Even for replicas
where the windows have changed, the slot number has not changed. -/
theorem seats_of_slots {i : ℕ} (s : Day i)
    (near : NearSplit v D₁ radius left right δ Bc i)
    (full : bothSlots i) : seats₀ (chosen i) s := by
  refine ⟨near, ?_⟩
  intro ν j l z x mc ma levels
  have back : ((addr₀ s.layout.choose ν j 0).symm z) = l :=
    Equiv.symm_apply_apply _ _
  refine ⟨(s.layout.choose_spec ν j x z.2).trans (congrArg (raw i ν (s.alt ν) j) back),
    fun rep => ?_, full ν j x z.2⟩
  exact (slot_replica (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
    s.layout.choose ν j rep z).trans (congrArg Fin.val back)

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ t, MarkedCharts.SeedFrames (hall t)}
  {levels : ∀ i, Request (2 * f.π.a) d → (design₀.lists (u₀.depth (i + 2))).plan.Active → Sd → ℕ}

open PreparedPlan.DirectCommon

private theorem order_at_count {k J α : ℝ} {N M : ℕ}
    {x : ReadingOrder k J α N} {y : ReadingOrder k J α M}
    (h : N = M) (same : HEq x y) : x = y.atCount h := by
  subst N
  cases eq_of_heq same
  rfl

set_option quotPrecheck false in
local notation "seat₀" i:max =>
  Seat systems (fr.arc.band ((Register.schedule u₀ r.round).scale i)) (2 * f.π.a) d

local notation "order₀" => RegisteredOrder design₀ φ₀ q u₀ M y book mode refineAtIndex
  raw v (entry := entry) (η := η) pB chosen

set_option maxHeartbeats 400000 in
/-- Registration at the arc before the choice of chart phases. The given
index equivalence from the layout supplies the lift and the slot. -/
def RegisteredArc
    (arcOrder : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    {i : ℕ} (p : PlanAt i) : Prop :=
  ∀ ν : RQ,
    let arc := arcOrder i ν (p.alt ν) (base₀ i).2.1
    ∃ h : ((keys i).marks 0 ν (p.alt ν) : ℕ) = (original i).table.marks 0 ν (p.alt ν),
      HEq (⟨p.form ν .H, p.occ ν .H, p.route ν .H⟩ : ReadingOrder (level₀ i) J acc _) arc.issued ∧
      ∀ (e : ((keys i).marks 0 ν (p.alt ν) : ℕ) =
          Fintype.card (fr.Γ i) * (n i ν (decide (Test.H = .H)) : ℕ)) l,
        let z := Plant.index (fr.Γ i) (n i ν (decide (Test.H = .H))) (Fin.cast e l)
        (chosen i).arc ν .H z.1 z.2 = arc.seat (Fin.cast h l)

open HodgeBounds.FourierGates

/-- Transport the order and its assigned seats along the same equality
of alternatives. This eliminates the equality before any chart data or
individual seat is compared. -/
private theorem read_at_alt {A Γ : Type} {Ω : Type 1} [Fintype Γ] {n : ℕ+}
    {k J α : ℝ} (marks registerCount : A → ℕ) (level : A → Sd → ℕ)
    (issued : ∀ a, ArcOrder frames (level a) k J α (registerCount a) Ω)
    (seat : Γ → Fin n → Ω) {a b : A} (ab : a = b)
    (p : ReadingOrder k J α (marks b))
    (registered : ∃ h : marks b = registerCount b, HEq p (issued b).issued ∧
      ∀ (e : marks b = Fintype.card Γ * (n : ℕ)) l,
        let z := Plant.index Γ n (Fin.cast e l)
        seat z.1 z.2 = (issued b).seat (Fin.cast h l))
    (day : ReadingOrder k J α (marks a)) (same : HEq day p)
    (e : marks a = Fintype.card Γ * (n : ℕ)) {ℓ : PrescribedBranch ℂ}
    (read : ∀ l, ReadAt (day.2.1 l) ℓ day.2.2.S)
    (phases : ∀ l j z, (read l).phase j z =
      (read l).ψ ((day.2.1 l).chart.wire j z)) :
    (issued a).Reads day (fun l =>
      let z := Plant.index Γ n (Fin.cast e l)
      seat z.1 z.2) read := by
  subst b
  obtain ⟨h, order, seats⟩ := registered
  exact ⟨h, order_at_count h (same.trans order), seats e, phases⟩

set_option maxHeartbeats 400000 in
/-- The order at issue determines the day condition of both picks. Only
the phase comparison on the measured chart needs the reading of the day. -/
theorem condition_of_registered
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (orders : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    {i : ℕ} (p : PlanAt i) (s : Day i)
    (issued : order₀ entries p)
    (arc : RegisteredArc design₀ φ₀ q u₀ M y book mode refineAtIndex
      raw v (entry := entry) (η := η) pB chosen orders p)
    (reading : sameOrder p s) (phases : phases₀ s) :
    IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      chosen entries (IssuedArcReadings design₀ φ₀ q u₀ M y book mode refineAtIndex
        raw v (entry := entry) (η := η) (pB := pB) orders) i s := by
  constructor
  · intro ν j hj issued₀
    have h : ((keys i).marks 0 ν (s.alt ν) : ℕ) = (original i).table.marks 0 ν (s.alt ν) := by
      rw [reading.1]
      exact (issued ν j hj).1
    refine ⟨h, order_at_count h ?_⟩
    refine (reading.2 ν j).trans ?_
    dsimp only [issued₀]
    rw [reading.1]
    exact (issued ν j hj).2
  · intro ν
    exact read_at_alt (frames := frames)
      (fun a => (keys i).marks 0 ν a) (fun a => (original i).table.marks 0 ν a)
      (levels i ν) (fun a => orders i ν a (base₀ i).2.1)
      ((chosen i).arc ν .H) (congrFun reading.1 ν)
      ⟨p.form ν .H, p.occ ν .H, p.route ν .H⟩ (arc ν)
      ⟨s.form ν .H, s.occ ν .H, s.route ν .H⟩ (reading.2 ν .H)
      (s.layout.choose.2.2.2 0 ν .H) (s.read ν .H) (phases ν .H)

omit [∀ j, Fintype (A₁ j)] [∀ j b, Finite (ι j b)] in
set_option maxHeartbeats 400000 in
/-- The concrete predicate for both picks at the selected label. The original
seats are read before either pair is chosen. Price bounds are needed on the
cloud of each successful replica separately. -/
theorem paid_of_registered
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (level₀ i) J acc frames (levels i) (reserved i))
    (orders : ∀ i ν a, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν a) (level₀ i) J acc ((original i).table.marks 0 ν a) (seat₀ i))
    {i : ℕ} (p : PlanAt i)
    (issued : order₀ entries p)
    (arc : RegisteredArc design₀ φ₀ q u₀ M y book mode refineAtIndex
      raw v (entry := entry) (η := η) pB chosen orders p)
    (common : (original i).CommonOnTail (source₀ i).actual (source₀ i).offsets)
    (days : Tendsto (date₀ i) (result u₀ i).cloud atTop)
    (costs : ∀ᶠ m in atTop, (result u₀ i).success m →
      (original i).ObservedCosts (source₀ i).actual m (base₀ i).2.1 p.alt
        (result u₀ i).cloud (date₀ i))
    (near : NearSplit v D₁ radius left right δ Bc i)
    (full : bothSlots i)
    (format : ∀ ν j l, let z := raw i ν (p.alt ν) j l
      (p.occ ν j l).data.B = A₁ z ∧ HEq (p.occ ν j l).data.ι (ι z)) :
    PaidOrder design₀ origin φ₀ q u₀ M y book mode refineAtIndex
      raw v (ι := ι) (entry := entry) (η := η) pB radius left right chosen entries (D₁ := D₁)
      (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
        chosen entries (IssuedArcReadings design₀ φ₀ q u₀ M y book mode refineAtIndex
          raw v (entry := entry) (η := η) (pB := pB) orders)) p :=
  ⟨issued, common, days, costs,
    fun s _ => seats_of_slots design₀ φ₀ q u₀ M y book mode refineAtIndex
      raw v pB radius left right chosen s near full,
    format, fun s same _ _ _ phases =>
    condition_of_registered design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
      pB chosen entries orders p s issued arc same phases⟩

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
