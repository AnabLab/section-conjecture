import SectionConjecture.LogBound.TorusLevels.OrdinaryDay
import SectionConjecture.LogBound.TorusLevels.ArcOrder

/-!
# The H reading on the selected day

Trchoice 371–425. Fix the order at every request, alternative and
packet label. The H day uses the chosen arc seat at its original slot
and all the issued programs and chart phases at the selected label.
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

set_option maxHeartbeats 400000 in
/-- The indexed H orders are fixed for the original packet, with the
ledger levels at each issue. The same alternative and label select
both the occurrence and the original marked seat. -/
def IssuedArcReadings {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
    {levels : ∀ i, RQ → (alt₀ i) → Sd → ℕ}
    (orders : ∀ i ν y, (retained u₀ i).pkt.Label →
      ArcOrder frames (levels i ν y) (k₀ i) J acc ((original i).table.marks 0 ν y) (seat₀ i))
    (i : ℕ) (chosen : DayChoice design₀ φ₀ q u₀ (fr := fr) (n := n) vT sF i)
    (s : Day i) : Prop :=
  ∀ ν, (orders i ν (s.alt ν) (base₀ i).2.1).Reads
    (⟨s.form ν .H, s.occ ν .H, s.route ν .H⟩ : ReadingOrder (k₀ i) J acc _)
    (fun l => let z := address s.layout.choose ν .H 0 l
              chosen.arc ν .H z.1 z.2)
    (s.read ν .H)

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
