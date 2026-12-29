import SectionConjecture.LogBound.TorusLevels.ArcDay
import SectionConjecture.LogBound.TorusLevels.DaySlot
import SectionConjecture.LogBound.CatalogueLevels.MarkedBand

/-!
# Use a calibrated pair on the issued H arc

Trchoice 371–425 and trcal 114–189. At the index of the original mark
use the two additive charts of its marking. The slot and the paired
programs are taken from the same ordered belt, even at a repeated seat.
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
attribute [local instance] ordinaryDayLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] ordinaryDayDigit
attribute [local instance] ordinaryDayArena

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
open scoped Classical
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

attribute [local instance] daySlotInterpolation
attribute [local instance] daySlotRecentering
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

local notation "address" => slot (prices₀) (tables₀) q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "acc" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count (2 * f.π.a) d)

variable {vT : SeedEstimates.TourFormats} {sF : SeedEstimates.ScalarFormats}
  {bd : Scales.Band} {L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
  {Rv : vT.Reservation (2 * f.π.a) d bd hδ hB L₀}
  (pB : SeedEstimates.TourFormats.ScalarBills Rv sF)

local notation "Day" => IssuedDay (prices₀) (tables₀) q u₀ M y book mode refineAtIndex raw v
  (n := n)
  (entry := entry) (J := J) (δ := δ) (Bc := Bc) (η := η) (pB := pB)


set_option quotPrecheck false in
local notation "base₀" i:max => (retained u₀ i).basePoint (thin u₀ i) (result u₀ i)
set_option quotPrecheck false in
local notation "original" i:max => design₀.common (u₀.depth (i + 2))
  (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
  (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres

set_option quotPrecheck false in
local notation "k₀" i:max => ((((Register.schedule u₀ r.round).scale i) ^ 2 : ℕ) : ℝ)
open PreparedPlan.DirectCommon

set_option quotPrecheck false in
local notation "alt₀" i:max => (design₀.lists (u₀.depth (i + 2))).plan.Active
set_option quotPrecheck false in
local notation "seat₀" i:max =>
  Seat systems (fr.arc.band ((Register.schedule u₀ r.round).scale i)) (2 * f.π.a) d

namespace Admissible

variable (radius : ℕ) (left right : ∀ i, fr.Γ i → LongBlocks systems)
  (chosen : ∀ i, DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)

local notation "ValidDay" => Admissible design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v (ι := ι) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
  (η := η) (pB := pB) radius left right D₁

local notation "atH" => HPick design₀ origin φ₀ q u₀ M y book mode refineAtIndex
  raw v h (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc) (ι := ι) (H₁ := H₁)
  (η := η) (size := size) (pB := pB) radius left right chosen

open DigitWindows ActiveRegister

local notation "tol₀" => PassiveWindows.allowance (δ / 100) Bc
set_option quotPrecheck false in
local notation "steps" => (systems.shape.format width).levels r.window.lambda₀
local notation "slope₀" => (fun j => (v.σ j : ℝ))
set_option quotPrecheck false in
local notation "rounded" => (Register.retained u₀ r.round).k
local notation "sched" => Register.schedule u₀ r.round
local notation "input₀" => ThermalSamples.input u₀ y.V y.free

set_option maxHeartbeats 400000 in
/-- Payment at the original physical seat of a registered arc ticket.
The producer applies the prepared moving and scalar comparison on the
ticket from `IssuedArcReadings`, then calibrates that pair at the marked
target. It keeps the original chart and both programs before choosing
either chart change. -/
def MarkedArcPayment
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ i, RQ → (alt₀ i) → Sd → ℕ}
    (orders : ∀ i ν y, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν y) (k₀ i) J acc ((original i).table.marks 0 ν y) (seat₀ i))
    (hday : ∀ i, Day i → Prop) : Prop :=
  ∀ᶠ i in y.L.toFilter, ∀ (s : Day i), ValidDay (chosen i) s → hday i s →
    seedDomain (u := u₀) (z := z₀) i → ∀ (ν : RQ) (x : fr.Γ i) (b : Fin (n i ν true)),
      letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      let l := (address s.layout.choose ν .H 0).symm (x, b)
      let tag := entry i ν .H x b
      let a := orders i ν (s.alt ν) (base₀ i).2.1
      let τ := (base₀ i).2.2.1
      let ℓ := issuedBranch τ (s.orders ν .H) s.depths (k₀ i) (v.σ i)
      ∀ j : Fin ((original i).table.marks 0 ν (s.alt ν)), j.val = l.val →
        let row := a.issued.2.1 j
        let m := a.seat j
        (chosen i).arc ν .H x b = m →
        FullLift.Original y.g fr.arc steps radius rounded slope₀ i (fr.arcFlags i x) (right i x)
          m.marking m.ω (fr.splitArc y.g radius rounded slope₀ width r.window.lambda₀ right i x) →
        row.data.B = A₁ tag → HEq row.data.ι (ι tag) →
        ∀ ρ : ReadAt row ℓ a.issued.2.2.S, HEq ρ (s.read ν .H l) →
          (∀ t z, ρ.phase t z = ρ.ψ (row.chart.wire t z)) →
          HEq (s.read ν .H l).chart ρ.chart →
          ∃ p : SeedEstimates.ArchSlice.Paired (y.V i) (ι tag)
              (y.V i).c.fuel.ink z₀ (η i) J acc (v.σ i) H₁ (size tag),
            entryPrograms p.moving p.scalar = (a.belt.ticket j).measured ρ τ ∧
            ∃ (eM : CTag systems.moving.α (fr.arc.band ((sched).scale i)) ≃+ p.moving.Y)
              (eA : CTag (scalar systems).α (fr.arc.band ((sched).scale i)) ≃+ p.scalar.Y),
              p.moving.temp.width ≤ ScaleCap.width ∧ p.scalar.temp.width ≤ ScaleCap.width ∧
              let e := MarkedFibre.atBand (sch := sched) fr.arc steps i m.marking m.ω eM eA
              dist (p.y 0) (movingTarget fr.arc steps input₀ radius y.g.sheet rounded
                slope₀ i (right i x) e.1) ≤
                tol₀ / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u₀ i)))


set_option maxHeartbeats 400000 in
/-- Transfer the payment on the actual issued mark to both charts of that
same H occurrence. Apply `ArcOrder.Reads.at_slot` before selecting either
chart. Use its program and chart identities at the retained embedding, the
arc clause of `Admissible.seats` and `BandCharts.of_mark` at the marked
target. The measured chart must be the one at this ordinal even at a
repeated mark. -/
theorem arc_charts
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ i, RQ → (alt₀ i) → Sd → ℕ}
    (orders : ∀ i ν y, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν y) (k₀ i) J acc ((original i).table.marks 0 ν y) (seat₀ i))
    (hday : ∀ i, Day i → Prop)
    (reads : ∀ i s, hday i s → IssuedArcReadings design₀ φ₀ q u₀ M y book mode
      refineAtIndex raw v (pB := pB) orders i (chosen i) s)
    (pay : MarkedArcPayment design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
      (pB := pB) (D₁ := D₁) (ι := ι) (entry := entry) (H₁ := H₁) (η := η) (size := size)
      radius left right chosen orders hday) :
    PaidArcCharts design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
      (D₁ := D₁) (n := n) (entry := entry) (J := J) (δ := δ) (Bc := Bc)
      (ι := ι) (H₁ := H₁) (η := η) (size := size) radius left right chosen hday := by
  refine pay.mono fun i paid => ?_
  intro s valid actual hs ν x b
  let regular := (y.V i).c.fuel.regular
  let laws := (y.V i).laws
  let l := (address s.layout.choose ν .H 0).symm (x, b)
  let a := orders i ν (s.alt ν) (base₀ i).2.1
  have slot_eq : address s.layout.choose ν .H 0 l = (x, b) :=
    Equiv.apply_symm_apply _ _
  refine fun hB hι => ?_
  refine ((reads i s actual ν).at_slot l).elim fun j mark => ?_
  refine mark.2.2.2.elim fun ρ obs => ?_
  have issued : (chosen i).arc ν .H x b = a.seat j := by
    have seat := mark.2.1
    change (chosen i).arc ν .H ((address s.layout.choose ν .H 0) l).1
      ((address s.layout.choose ν .H 0) l).2 = a.seat j at seat
    rw [slot_eq] at seat
    exact seat
  have lift : FullLift.Original y.g fr.arc steps radius rounded slope₀ i (fr.arcFlags i x)
      (right i x) (a.seat j).marking (a.seat j).ω
      (fr.splitArc y.g radius rounded slope₀ width r.window.lambda₀ right i x) := by
    rw [← issued]
    let atSeat (z : fr.Γ i × Fin (n i ν true)) : Prop :=
      let m := (chosen i).arc ν .H z.1 z.2
      FullLift.Original y.g fr.arc steps radius rounded slope₀ i (fr.arcFlags i z.1)
        (right i z.1) m.marking m.ω
        (fr.splitArc y.g radius rounded slope₀ width r.window.lambda₀ right i z.1)
    exact (congrArg atSeat slot_eq).mp (valid.seats.2 ν .H l).2.2.2
  have row : (a.issued.2.1 j).data = (s.occ ν .H l).data :=
    (a.belt.programs j).trans mark.2.2.1.symm
  have test := obs.2.2 (base₀ i).2.2.1
  refine (paid s valid actual hs ν x b j mark.1 issued lift
      ((congrArg EntryPrograms.B row).trans hB)
      ((congr_arg_heq EntryPrograms.ι row).trans hι) ρ obs.1 obs.2.1 test.2).elim fun p hp => ?_
  refine hp.2.elim fun eM hm => hm.elim fun eA ha' => ?_
  have charts := BandCharts.of_mark (a := q.lists) (ha := ha) (hc := q.costs) (u := u₀)
    (Y := y) (q := v) (W := systems) (width := width) (P := radius) (i := i)
    (ε := acc) fr.arc (right i x) p tol₀ (a.seat j).marking (a.seat j).ω
    eM eA ha'.1 ha'.2.1 ha'.2.2
  exact ⟨p, hp.1.trans test.1, ⟨charts⟩⟩

set_option maxHeartbeats 400000 in
/-- Use exactly the day condition of the ordinary pick, conjoined there
with the H orders of these same retained packets. -/
theorem h_pick_of_marked
    {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ i, RQ → (alt₀ i) → Sd → ℕ}
    (orders : ∀ i ν y, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν y) (k₀ i) J acc ((original i).table.marks 0 ν y) (seat₀ i))
    {reserved : ∀ _ : ℕ, _}
    (entries : ∀ i, (original i).IssuedEntries (k₀ i) J acc frames (levels i) (reserved i))
    (pay : MarkedArcPayment design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v
      (pB := pB) (D₁ := D₁) (ι := ι) (entry := entry) (H₁ := H₁) (η := η) (size := size)
      radius left right chosen orders
      (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
        (pB := pB) chosen entries
        (IssuedArcReadings design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
          (pB := pB) orders))) :
    atH (IssuedDayCondition design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
      (pB := pB) chosen entries
      (IssuedArcReadings design₀ φ₀ q u₀ M y book mode refineAtIndex raw v
        (pB := pB) orders)) := by
  refine h_pick_of_charts design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v h
    (pB := pB) radius left right chosen _ ?_
  exact arc_charts design₀ origin φ₀ q u₀ M y book mode refineAtIndex raw v (pB := pB)
    radius left right chosen orders _ (fun _ _ hs => hs.2) pay

end Admissible
end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
