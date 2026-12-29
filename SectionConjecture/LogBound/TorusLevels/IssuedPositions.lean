import SectionConjecture.LogBound.CatalogueLevels.IssuedCharts
import SectionConjecture.LogBound.CatalogueLevels.RawOrders
import SectionConjecture.LogBound.TorusLevels.IssuedSlots

/-!
# The charts and prices of one retained receipt

Trchoice 348–405. The issued counts and calendar of the one active mode
give the number of windows on the thermal sample. Take the canonical
product order. Pay for the disks on every marking before testing any
receiver list or choosing a cell.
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
local instance positionCheckLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance positionCheckDigit : Digit := ⟨2, Nat.prime_two⟩
local instance positionCheckArena : Arena.Facts := Arena.Facts.holds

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

variable (book : ∀ i, g.Receipt q u₀ i (M i))
  (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (g.plans (u₀.depth (i + 2))).extra)
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+} {i : ℕ}
  {alt : Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active}

open Plant.Readings
open scoped Classical
local notation "keys" => termsAt g tables q u₀ M book
local notation "counts" => countsAt g tables q u₀ M book
local notation "placed" => Indexed g tables q u₀ M book α σ mode refineAtIndex

/-- The calendar before restoring the selected label. -/
abbrev calendarsAt (i : ℕ) :=
  (tables (u₀.depth (i + 2)) (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2)))
    (book i).start (book i).accurate (retained u₀ i).pkt (book i).centres).2

local notation "cal" => calendarsAt g tables q u₀ M book

set_option maxHeartbeats 400000 in
/-- Every replica of the packet has its full order on the original
sample. The lengths are stabilized simultaneously at every alternative.
Each chart uses the calendar of its own alternative. -/
theorem issued_positions [Nonempty (fr.Γ i)] (h : placed fr.Γ n i alt) (m : ℕ) :
    ∃ s : Positions (w := z₀) (k := (Register.schedule u₀ r.round).scale) (Γ := fr.Γ) (i := i)
      (n := fun ν j => n i ν (decide (j = .H))) (a := y.V i) (u := result u₀ i)
      (e := fun _ _ => (σ i : ℝ)) m alt (fun l => (counts i).len l m),
      ∀ c, HEq (s.V c) (cal i (alt c.1).1) := by
  let V := cal i
  obtain ⟨hp, hL, sizes⟩ := y.raw_orders i (g.plans (u₀.depth (i + 2))).Active
    (fun a => a.1.exponent) (fun a => V a.1) (keys i) m
  have hs (c : RQ × Test) : (alt c.1).1.exponent = (σ i : ℝ) := by
    change ((alt c.1).1.val.val.2.1 : ℝ) = _
    rw [h.1 c.1]
  have hk := congrArg (fun n : ℕ => (n : ℝ)) (RowAssembly.Lists.scale u₀ i)
  have same (c : RQ × Test) :
      WindowCalendar z₀ (r.round.k (q.lists.index (u₀.index (i + 2)) (u₀.depth (i + 2))))
        (alt c.1).1.exponent =
      WindowCalendar z₀ (((Register.schedule u₀ r.round).scale i ^ 2 : ℕ) : ℝ) (σ i : ℝ) := by
    rw [hs c, hk]
  let W (c : RQ × Test) := cast (same c) (V (alt c.1).1)
  obtain ⟨_, hW⟩ := sizes (fr.Γ i) alt (fun ν j => n i ν (decide (j = .H)))
    (fun _ _ => (σ i : ℝ)) hs (fun c => h.2.2.2 m c.1 c.2)
  refine ⟨⟨_, hp, hL, W, ?_⟩, fun c => cast_heq _ _⟩
  obtain ⟨o₀, _⟩ := hW W
  intro c
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (o₀ c)

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

variable {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (σ i : ℝ)) t₀}
  (R : JointReading D₁ δ Bc n (fun i _ _ => (σ i : ℝ))) (hi : i ∈ R.domain)
  (h : Indexed g tables q u₀ M book α σ mode refineAtIndex fr.Γ n i alt)

set_option maxHeartbeats 400000 in
include h in
/-- The exact packet chart positions and a paid book at every
sufficiently late replica, even before restricting to successes. -/
theorem issued_charts :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    let read := R.readings i hi
    ∀ᶠ m in atTop, ∃ (s : Positions (w := z₀) (k := (Register.schedule u₀ r.round).scale)
        (Γ := fr.Γ) (i := i) (n := fun ν j => n i ν (decide (j = .H)))
        (a := y.V i) (u := result u₀ i) (e := fun _ _ => (σ i : ℝ))
        m alt (fun l => (counts i).len l m))
      (b : Charts (p₀ := (R.planted i hi).1) (m := m)),
      (∀ c, HEq (s.V c) (cal i (alt c.1).1)) ∧ Plant.Readings.Prepared read s b := by
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  let read := R.readings i hi
  let := read.inhabited
  exact Plant.Readings.prepare_series (Γ := fr.Γ) (i := i) (k := (Register.schedule u₀ r.round).scale)
    (a := y.V i) (u := result u₀ i) (alt := alt) (len := fun m l => (counts i).len l m)
    (ok := fun _ s => ∀ c, HEq (s.V c) (cal i (alt c.1).1)) read
    (issued_positions g tables q u₀ M y book α σ mode refineAtIndex (fr := fr) h)

set_option maxHeartbeats 400000 in
include h in
/-- Receiver tests for these exact books suffice on the original
packet. Both the price and the distance are fixed in the test. -/
theorem sameDay_of_menus
    (menus :
      letI := (y.V i).c.fuel.regular
      letI := (y.V i).laws
      PhaseTest (Γ := fr.Γ) (i := i) (k := (Register.schedule u₀ r.round).scale)
        (a := y.V i) (u := result u₀ i) (v := (retained u₀ i).cloud.batch)
        (alt := alt) (length := fun m l => (counts i).len l m) (R.readings i hi)
        (fun _ s => ∀ c, HEq (s.V c) (cal i (alt c.1).1)) place (retained u₀ i).reports
        (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
        t₀ fr.good D₁.distance (fun m l ν a => (counts i).price l m ν (alt ν) a)) :
    SameDay g tables q u₀ M y α σ mode n R i hi := by
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  have paid := issued_charts g tables q u₀ M y book α σ mode refineAtIndex R hi h
  have hr := PhaseTest.replicas (Γ := fr.Γ) (i := i) (k := (Register.schedule u₀ r.round).scale)
    (a := y.V i) (u := result u₀ i) (v := (retained u₀ i).cloud.batch)
    (alt := alt) (length := fun m l => (counts i).len l m) (R.readings i hi)
    (fun _ s => ∀ c, HEq (s.V c) (cal i (alt c.1).1)) place (retained u₀ i).reports
    (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
    t₀ fr.good D₁.distance (fun m l ν a => (counts i).price l m ν (alt ν) a) menus paid
  exact ⟨book i, alt, h.1, hr.mono fun m hm hs => ⟨h.2.2.2 m, hm hs⟩⟩

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
