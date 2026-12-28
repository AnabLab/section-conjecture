import SectionConjecture.LogBound.TorusLevels.ResetExtension
import SectionConjecture.LogBound.TorusLevels.IssuedOrdinal
import SectionConjecture.LogBound.CatalogueLevels.NearSplit

/-!
# The day on a registered issue

Trsync 100–131 and trmean 190–268. Use the original physical matching and
the receipt of this index. The bank comparison is on the successful cloud
at the raw calendar day. The geometric identification is an extra input.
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
local instance registeredDayLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance registeredDayDigit : Digit := ⟨2, Nat.prime_two⟩
local instance registeredDayArena : Arena.Facts := Arena.Facts.holds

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
    (design₀.direct.framed.issue.toMatching φ₀)) (design₀.direct.framed.issue.registers φ₀) q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
open OAI.AlgebraicGeometry.ZilberPink
open Grid ValuedLattice DigitWindows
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

local notation "rows" => Layout (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "address" => slot (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

local notation "Day" => IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)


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
set_option quotPrecheck false in
local notation "calendar₀" i:max => ((tables₀) (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres).2

set_option maxHeartbeats 400000 in
/-- Read the actual extension at the selected calendar day, for the four ordinary tests.
The H operand is not read here: its form is still open (#4668, comment 8151018961), and
the ordinary part does not depend on it. -/
def AtReplica {i : ℕ} (s : Day i) (m l₁ : ℕ) : Prop :=
  let nRaw := thin u₀ i ((result u₀ i).index l₁)
  let lab := (base₀ i).2.1
  ∃ hn : (original i).counts.start m ≤ nRaw,
    ∀ (ν : RQ) (j : Test) (hj : j ≠ .H),
      let alt := s.alt ν
      let cal := ((calendar₀ i) alt.1).raw m
      let order := Plant.Readings.packetOrder
        (L := (original i).counts.len nRaw m ν alt)
        (W := (cal.window nRaw : ℕ)) rfl (s.layout.choose.2.2.2 m ν j)
      let indexed := finCongr ((s.layout.choose.2.2.2 0 ν j).symm)
      ∃ u : ResetExtension indexed (s.occ ν j) (s.route ν j) m nRaw (cal.window nRaw : ℕ)
          (fun t => (cal.size t : ℕ)) order,
        let bank := (source₀ i).actual nRaw m ν alt j hj lab
        let costs := (source₀ i).offsets m ν alt j lab
        (original i).Retained hn ν alt j bank costs.1 costs.2 ∧ HEq bank u.bank

set_option maxHeartbeats 400000 in
/-- The slot of a passive variable is an ordinary coordinate. The two
private axes are left for the later rotation. -/
def PassiveAt {i : ℕ} (s : Day i) : Prop :=
  ∀ ν j l₁ t (b : (s.occ ν j l₁).data.moving.Passive t),
    let z := base₀ i
    let route := s.route ν j
    let u := (s.occ ν j l₁).chart.wire t b.val
    ∃ idx, (route.slot u).val = Fin.val idx ∧
        route.shift u * ((z.1 idx).toCircle ^ (route.wind u : ℕ)) =
          (s.read ν j l₁).phase t b.val

/-- For the four ordinary tests, the phase of every wire, the axes included, is the phase
of its point of the re-read chart (trmark 189–220). Repeated wires of an occurrence keep one
placement. The H occurrences are left to the H normalization. -/
def PhasesAt {i : ℕ} (s : Day i) : Prop :=
  ∀ ν (j : Test), j ≠ .H → ∀ l₁ t (z : ((s.occ ν j l₁).data.moving.r t).A),
    (s.read ν j l₁).phase t z = (s.read ν j l₁).ψ ((s.occ ν j l₁).chart.wire t z)


/-- The seat on the original full fibre, before a new choice of preparation. -/
structure Seat (W : MarkedWires.Systems) (K : Region) (h d : ℕ) where
  R : Ingress W K h d
  Ω : Type
  marking : MarkedFibre R Ω
  ω : Ω

local notation "scale₀" => Flags.Survey.Schedule.scale (Register.schedule u₀ r.round)
local notation "k₀" => Scales.Rounded.k (Register.retained u₀ r.round)
local notation "slope₀" => (fun j => (v.σ j : ℝ))

/-- The two marked seats come from the original enumeration on the spread.
At the application they are the two pullbacks in Framed.selected_ordinal.
One bill pair and one order apply to the entire request and test. -/
structure DayChoice (vT : SeedEstimates.TourFormats) (sF : SeedEstimates.ScalarFormats)
    (i : ℕ) where
  bill : RQ → Test → vT.Z × sF.Z
  orders : RQ → Test → PriceChange.RoleSlots.Orders
  depths : PriceChange.RoleSlots.Depths
  common : ∀ ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) →
    Seat systems (fr.common.band (scale₀ i)) (2 * f.π.a) d
  arc : ∀ ν (j : Test), fr.Γ i → Fin (n i ν (decide (j = .H))) →
    Seat systems (fr.arc.band (scale₀ i)) (2 * f.π.a) d

local notation "choices₀" => DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF

set_option maxHeartbeats 400000 in
/-- The lift and slot are the ones given by the actual address. The measured
points are close to the full products. The two changes of marking describe
the full products exactly, before any prepared pair has been chosen. -/
def OriginalSeats (P : ℕ) (C A : ∀ i, fr.Γ i → LongBlocks systems)
    (L₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
      width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀)
    {i : ℕ} (chosen : choices₀ i) (s : Day i) : Prop :=
  NearSplit v L₁ P C A δ Bc i ∧
  ∀ ν j l₁,
    let z := address s.layout.choose ν j 0 l₁
    let x := z.1
    let mc := chosen.common ν j x z.2
    let ma := chosen.arc ν j x z.2
    let levels := (systems.shape.format width).levels r.window.lambda₀
    entry i ν j x z.2 = raw i ν (s.alt ν) j l₁ ∧
    (∀ rep, ((address s.layout.choose ν j rep).symm z).val = l₁.val) ∧
    FullLift.Original y.g fr.common levels P k₀ slope₀ i (fr.mainFlags i x) (C i x)
      mc.marking mc.ω (fr.splitCommon y.g P k₀ slope₀ width r.window.lambda₀ C i x) ∧
    FullLift.Original y.g fr.arc levels P k₀ slope₀ i (fr.arcFlags i x) (A i x)
      ma.marking ma.ω (fr.splitArc y.g P k₀ slope₀ width r.window.lambda₀ A i x)

set_option maxHeartbeats 400000 in
/-- Both picks inspect the same issued day. The physical matching is on
the given design. Its registers are used for the book, marking counts and calendar. -/
structure Admissible (P : ℕ) (C A : ∀ i, fr.Γ i → LongBlocks systems)
    (L₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
      width r.window.lambda₀ (fun i => (v.σ i : ℝ)) t₀)
    {i : ℕ} (chosen : choices₀ i) (s : Day i) : Prop where
  bills : ∀ ν j, (s.bills ν j).bill = chosen.bill ν j
  orders : s.orders = chosen.orders
  depths : s.depths = chosen.depths
  seats : OriginalSeats design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
    P C A L₁ chosen s
  passive : PassiveAt design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB) s
  phases : PhasesAt design₀ φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB) s
  extensions : ∀ᶠ m in atTop, (result u₀ i).success m →
    ∀ᶠ l₁ in (result u₀ i).cloud,
      AtReplica design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
        s m l₁
  format : ∀ ν j x b,
    let l₁ := (address s.layout.choose ν j 0).symm (x, b)
    let tag := raw i ν (s.alt ν) j l₁
    (s.occ ν j l₁).data.B = A₁ tag ∧ HEq (s.occ ν j l₁).data.ι (ι tag)


namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

local notation "ValidDay" => Admissible design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (η := η) (pB := pB) radius left right D₁

local notation "ProgramEquality" => IssuedRead (prices₀) (tables₀) q u₀ M y book mode
  refineAtIndex raw v h (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (ι := ι) (H₁ := H₁) (η := η) (size := size) (pB := pB)

/-- One day, from some retained index on, before any marked pair, for all five tests
together (trsync 100–131). `hday` is the further condition on the actual issued day: its
ordinary provenance and the H normalization. It is the same for both picks. -/
def DayExists (hday : ∀ i, Day i → Prop) : Prop :=
  ∀ᶠ i in y.L.toFilter, ∃ s : Day i, ValidDay (chosen i) s ∧ hday i s

/-- Program equality is an explicit obligation at the chosen ordinary seat.
The existence of a paid pair in isolation does not establish it. Only the days with
`hday` are inspected, the same condition as in `DayExists` and for the H pick. -/
def OrdinaryPick (hday : ∀ i, Day i → Prop) : Prop :=
  ∀ᶠ i in y.L.toFilter, ∀ (s : Day i), ValidDay (chosen i) s → hday i s →
    ∀ (hs : seedDomain (u := u₀) (z := z₀) i) (ν : RQ) (j : Test), j ≠ .H →
      ∀ x b, ∃ t, ProgramEquality s hs ν j x b t

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
