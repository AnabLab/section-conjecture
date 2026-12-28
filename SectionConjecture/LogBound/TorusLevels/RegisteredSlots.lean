import SectionConjecture.LogBound.TorusLevels.RetainedWindows
import SectionConjecture.LogBound.TorusLevels.IssuedSlots
import SectionConjecture.LogBound.CatalogueLevels.SlotLinks

/-!
# One physical reading on the registered slots

For #2098, trchoice 348–405 and trsync 100–164. Choose the five families
of charts through the same menu alternative and frame ordinals. Keep the two
original chart maps and the resulting plant for the later replica comparison.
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
local instance bookedSlotLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance bookedSlotDigit : Digit := ⟨2, Nat.prime_two⟩
local instance bookedSlotArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)

variable (q : Selected g.data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {fr : JointPlan.Frame W.shape (2 * f.π.a) d}

variable (book : ∀ i, g.Receipt q u₀ i (M i))
  (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (g.plans (u₀.depth (i + 2))).extra)
  {Z : Type}

local notation "keys" => termsAt g tables q u₀ M book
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

open ProbeProducts BoundaryCosts

variable {P₀ : ℕ} {C A₀ : ∀ i, fr.Γ i → LongBlocks W}

local notation "layout₀" => Layout g tables q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "address₀" => slot g tables q u₀ M book v.α v.σ mode refineAtIndex fr.Γ
local notation "data₀" => SlotData v width δ Bc P₀ C A₀ ι J H₁ η size entry

set_option maxHeartbeats 400000 in
/-- For one retained slope and mode, fix one layout at each index and take
all chart data on its actual registered positions. The resulting witness
keeps the plant equality needed by the proof of the arithmetic order. -/
theorem registered_slots (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (near : ∀ᶠ i in y.L.toFilter, NearSplit v D₁ P₀ C A₀ δ Bc i)
    (good : ∀ i, (Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active) →
      ∀ ν j x b, data₀ i ν j x b → Prop)
    (pick : ∀ᶠ i in y.L.toFilter, ∃ alt, ∃ order : layout₀ i alt,
      ∀ ν j (l : Fin ((keys i).marks 0 ν (alt ν))),
        let z := address₀ order.choose ν j 0 l
        ∃ t, good i alt ν j z.1 z.2 t) :
    ∃ R : JointReading D₁ δ Bc n (fun i _ _ => v.σ i), ∀ i hi,
      ∃ alt, layout₀ i alt ∧
        ∃ (hs : seedDomain (u := u₀) i) (he : NearSplit v D₁ P₀ C A₀ δ Bc i)
          (V : ∀ ν j x b, data₀ i ν j x b),
          R.planted i hi = movingPlant (h := h) (hs := hs) (entry := entry)
            (fun ν j x b => (V ν j x b).link h hs he) ∧
          ∀ ν j x b, good i alt ν j x b (V ν j x b) := by
  let Day := fun i => {alt // layout₀ i alt}
  let Addr := fun i (o : Day i) ν (_ : Test) => Fin ((keys i).marks 0 ν (o.val ν))
  have chooseDay : ∀ᶠ i in y.L.toFilter, ∃ o : Day i, ∀ ν j (l : Addr i o ν j),
      let z := address₀ o.property.choose ν j 0 l
      ∃ t, good i o.val ν j z.1 z.2 t := by
    filter_upwards [pick] with i hi
    obtain ⟨alt, ho, hv⟩ := hi
    exact ⟨⟨alt, ho⟩, hv⟩
  obtain ⟨R, hR⟩ := JointReading.of_slots h hz near (Day := Day) (Addr := Addr)
    (fun _ o ν j => address₀ o.property.choose ν j 0)
    (fun i o => good i o.val) chooseDay
  refine ⟨R, fun i hi => ?_⟩
  obtain ⟨o, witness⟩ := hR i hi
  exact ⟨o.val, o.property, witness⟩

set_option maxHeartbeats 400000 in
/-- Use the registered chart data in the comparison on the original reports.
The marked layout is fixed at the retained index before the replica filter. -/
theorem registered_days (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (near : ∀ᶠ i in y.L.toFilter, NearSplit v D₁ P₀ C A₀ δ Bc i)
    (good : ∀ i, (Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active) →
      ∀ ν j x b, data₀ i ν j x b → Prop)
    (pick : ∀ᶠ i in y.L.toFilter, ∃ alt, ∃ order : layout₀ i alt,
      ∀ ν j (l : Fin ((keys i).marks 0 ν (alt ν))),
        let z := address₀ order.choose ν j 0 l
        ∃ t, good i alt ν j z.1 z.2 t)
    {R₀ : ℕ} (hr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand W.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ (fun i => (v.σ i : ℝ)))
    (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (run : ∀ R : JointReading D₁ δ Bc n (fun i _ _ => v.σ i),
      ∀ᶠ i in y.L.toFilter, ∀ (hi : i ∈ R.domain) alt, layout₀ i alt →
        ∀ (hs : seedDomain (u := u₀) i) (he : NearSplit v D₁ P₀ C A₀ δ Bc i)
          (V : ∀ ν j x b, data₀ i ν j x b),
          R.planted i hi = movingPlant (h := h) (hs := hs) (entry := entry)
            (fun ν j x b => (V ν j x b).link h hs he) →
          (∀ ν j x b, good i alt ν j x b (V ν j x b)) →
          AtWindows g tables q u₀ M y book v.σ R hi alt) :
    ∃ R : JointReading D₁ δ Bc n (fun i _ _ => v.σ i),
      ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain,
        SameDay g tables q u₀ M y v.α v.σ mode n R i hi := by
  obtain ⟨R, hR⟩ := registered_slots g tables q u₀ M y book mode refineAtIndex raw v h
    hz near good pick
  refine ⟨R, sameDays_of_windows g tables q u₀ M y book v.α v.σ mode refineAtIndex R hr hh ?_⟩
  filter_upwards [R.large, run R] with i hi live
  obtain ⟨alt, lay, hs, he, V, same, hv⟩ := hR i hi
  exact ⟨hi, alt, lay.choose, live hi alt lay hs he V same hv⟩

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
