import SectionConjecture.LogBound.TorusLevels.IssuedOrders
import SectionConjecture.LogBound.CatalogueLevels.MovingReading

/-!
# Reading the original marked slots at the moving pair

Trchoice 348–405 and trsync 100–164. Label every slot of every alternative
on the packet before restricting to the chosen mode. Use the order of
the full fibre, with no restriction to the good lifts. Install the linked
seeds on these exact slots, retaining all the further tests on each seed.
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
local instance slotCheckLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance slotCheckDigit : Digit := ⟨2, Nat.prime_two⟩
local instance slotCheckArena : Arena.Facts := Arena.Facts.holds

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

/-- The marked slot on the original packet. The tag may include the
marking itself and the data of both operands before evaluation. -/
abbrev Tags (Z : Type) :=
  ∀ i ν (a : (g.plans (u₀.depth (i + 2))).Active), Test → Fin ((keys i).marks 0 ν a) → Z

variable (raw : Tags g tables q u₀ M book Z)

section Slots

variable (Γ : ℕ → Type) [∀ i, Fintype (Γ i)]

/-- An address in the issued order. Use the enumeration of Readings.entry
also used by physicalBook. No permutation is left to choose on a cell. -/
def slot {n : ℕ → RQ → Bool → ℕ+} {i : ℕ} {alt : RQ → (g.plans (u₀.depth (i + 2))).Active}
    (hi : placed Γ n i alt) (ν : RQ) (j : Test) (m : ℕ) :
    Fin ((keys i).marks m ν (alt ν)) ≃ Γ i × Fin (n i ν (decide (j = .H))) :=
  (finCongr (hi.2.2.2 m ν j)).trans (Plant.index (Γ i) _)

/-- A different replica can change the windows but preserves each
marked slot, including its ordinal number. -/
theorem slot_replica {n : ℕ → RQ → Bool → ℕ+} {i : ℕ}
    {alt : RQ → (g.plans (u₀.depth (i + 2))).Active}
    (hi : placed Γ n i alt) (ν : RQ) (j : Test) (m : ℕ)
    (x : Γ i × Fin (n i ν (decide (j = .H)))) :
    ((slot g tables q u₀ M book α σ mode refineAtIndex Γ hi ν j m).symm x).val =
      ((slot g tables q u₀ M book α σ mode refineAtIndex Γ hi ν j 0).symm x).val := rfl

/-- A record of the selected entries in the original numbering. -/
def Layout (n : ℕ → RQ → Bool → ℕ+)
    (entry : ∀ i ν (j : Test), Γ i → Fin (n i ν (decide (j = .H))) → Z) (i : ℕ)
    (alt : RQ → (g.plans (u₀.depth (i + 2))).Active) : Prop :=
  ∃ hi : placed Γ n i alt, ∀ ν j x b,
    entry i ν j x b = raw i ν (alt ν) j
      ((slot g tables q u₀ M book α σ mode refineAtIndex Γ hi ν j 0).symm (x, b))

include hf in
/-- Pull back the entire issued array at once. The dummy entry outside
the large set will never occur in a reading. -/
theorem issued_layout [Nonempty Z] (hl : ∀ i, (lifts : ℕ) = Fintype.card (Γ i))
    {common arc : ℕ → ℚ → ℚ → ℕ → Prop}
    (hp : ∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (α i) (σ i) (mode i)) :
    ∃ (n : ℕ → RQ → Bool → ℕ+) (entry : ∀ i ν (j : Test),
        Γ i → Fin (n i ν (decide (j = .H))) → Z),
      ∀ᶠ i in y.L.toFilter, ∃ alt,
        Layout g tables q u₀ M book α σ mode refineAtIndex raw Γ n entry i alt := by
  obtain ⟨n, hn⟩ := issued_orders g tables q u₀ M y book hf α σ mode refineAtIndex Γ hl hp
  let entry (i : ℕ) (ν : RQ) (j : Test) (x : Γ i) (b : Fin (n i ν (decide (j = .H)))) :=
    if hi : ∃ alt, placed Γ n i alt then
      raw i ν (hi.choose ν) j
        ((slot g tables q u₀ M book α σ mode refineAtIndex Γ hi.choose_spec ν j 0).symm (x, b))
    else Classical.ofNonempty
  refine ⟨n, entry, ?_⟩
  filter_upwards [hn] with i hi
  refine ⟨hi.choose, hi.choose_spec, fun ν j x b => ?_⟩
  exact dite_eq_left hi

end Slots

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
  (good : ∀ i hs ν j x b, MovingEntry ι J H₁ η size entry h i hs ν j x b → Prop)

local notation "rows" => Layout g tables q u₀ M book v.α v.σ mode refineAtIndex raw fr.Γ n entry
local notation "address" => slot g tables q u₀ M book v.α v.σ mode refineAtIndex fr.Γ

/-- Select the linked entries on the actual issued positions. At each
retained height keep one dependent pair of the plant and its links
for all later draws. The extra test may identify the two preparations
with the issued data at that slot. -/
theorem issued_reading (hz : 1 - r.window.δ / 2 ≤ z₀.βmax)
    (orders : ∀ᶠ i in y.L.toFilter, ∃ alt, rows i alt)
    (pick : ∀ᶠ i in y.L.toFilter, ∀ alt (order : rows i alt),
      ∀ hs ν j (l : Fin ((keys i).marks 0 ν (alt ν))),
        let z := address order.choose ν j 0 l
        ∃ t, good i hs ν j z.1 z.2 t) :
    ∃ R : JointReading D₁ δ Bc n (fun i _ _ => v.σ i), ∀ i hi,
      (∃ alt, rows i alt) ∧
      ∃ day : MovingDay ι J H₁ η size entry h i,
        R.planted i hi = movingPlant (h := h) (hs := day.inner) (entry := entry) day.pair ∧
        ∀ ν j x b, good i day.inner ν j x b (day.pair ν j x b) := by
  refine JointReading.moving good hz ?_ orders
  filter_upwards [orders, pick] with i ⟨alt, order⟩ hp
  intro hs ν j x b
  let pos := address order.choose ν j 0
  obtain ⟨l, hl⟩ := pos.surjective (x, b)
  have he := hp alt order hs ν j l
  change ∃ t, good i hs ν j (pos l).1 (pos l).2 t at he
  rw [hl] at he
  exact he

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
