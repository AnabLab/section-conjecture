import SectionConjecture.LogBound.JointPlan.Centres.GenericIssue
import SectionConjecture.LogBound.OperandCosts.ProgramPairs
import SectionConjecture.LogBound.TorusLevels.HTime

/-!
# Issuing the ordered frames and the two expansions together

Trchoice 348–405 and trperiod 854, 978. The unstruck operands are compiled from
one priced placement on one spread. At H the time and error axes and the common
axes are chosen for the instruction before its labels, with both expansions on
the same frame at each label. No retained schedule or successful draw is used.

The remaining existence target is `Nonempty (GateSequence.IssuedDesign …)` for
the original preselected programs. Inputs are the growing prepared plans, the
spread covers and designs, delays, sample and cusp counts, actual placements,
allocations and expansions, their prices and estimates and the slice coverage.
In particular the raw leaves at the issued orders and their arithmetic bounds
still have to come from the moving and H constructions (doubts 3 and 4).
The slice coverage already needs the original-law trace cover of doubt 4a.

From those inputs `IssueData.framed` computes the generic table, unstruck
operand pairs and their depths. `IssuedDesign.framed` assembles the family for
all centres. The comparisons on a successful sample are later obligations.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue
open scoped Classical

namespace HSlots

/-- The same time, errors and ordinary axes at every label of an instruction. -/
structure Allocation (o d : ℕ) (Λ : Type) (m₀ : ℕ) (K α charge : ℝ) where
  slots : HSlots o d
  axes : slots.ArcAxes Λ
  divides : m₀ ∣ (axes.e none : ℕ)
  time : axes.S none = charge * K ^ α

variable {D : Design} {h o n d : ℕ} {Λ : Type} [Fintype Λ] {m₀ : ℕ} {K α charge : ℝ}

/-- The actual expansions on a label, with their last gates. -/
structure Expansions (a : Allocation o d Λ m₀ K α charge) (P : HProgram D h o n d) where
  s' : GrowthBudget a.slots.K (Sum.elim a.axes.e a.slots.e)
  leaf' : ∀ i, D.I → MovingLeaf n d (Option Λ ⊕ a.slots.L) (P.F.B i).W.gen.portLayout.port
  last : ∀ i, Bool → (Block (P.F.B i).W.gen.portLayout (Option Λ ⊕ a.slots.L) a.slots.K)ˣ
  s : GrowthBudget a.slots.K a.slots.e
  leaf : ∀ i, D.I → MovingLeaf n d a.slots.L (P.F.B i).W.gen.portLayout.port
  eqn : P = program (F := P.F) a.axes s' leaf' last s leaf

end HSlots
end SectionConjecture.LogBound.OperandSheets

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
local instance issueDataLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issueDataDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issueDataArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

/-- The original purchases at one packet. The calendar lengths of both banks come
from the generic degrees of the very covers used for the geometric readings. -/
structure IssueData (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+) (i : ℕ)
    (hi : a.plan.threshold ≤ i) (P : Packet r E D B U.W t i w₁.w.q)
    (d : ℕ) (Y : Roof qbar Set.univ) (Λ : Type) [Fintype Λ] (m₀ : ℕ) (charge : ℝ) where
  spread : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active
  delay : ℕ → ℕ
  ns : ℕ
  ds : ℕ
  [sn : NeZero ns]
  [sd : NeZero ds]
  A : a.plan.ProgramPlacements P hi (a.calendar i hi)
    ((spread.generic.table lifts).prescription.instructions delay) ns ds
  allocation : ∀ n j, (a.plan.issuedCounts P hi (a.calendar i hi)
    ((spread.generic.table lifts).prescription.instructions delay)).start j ≤ n →
      ∀ (_ : Request (2 * f.π.a) d) (y : a.plan.Active),
        HSlots.Allocation ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)
          ds Λ m₀ (r.round.k i) y.1.val.val.1 charge
  expansion : ∀ n j hn ν y ℓ,
    HSlots.Expansions (allocation n j hn ν y) (A.program n j hn ν y ℓ)
  q : A.Priced
  η : ℝ
  hη : 0 < η
  room : a.plan.ScoreRoom ((spread.generic.table lifts).prescription.instructions delay) η
  cost : Placements.Prices a.plan i z₀
    ((spread.generic.table lifts).prescription.instructions delay).limit
  estimates : A.Estimates cost
  slices : (q.fixedPairs hη room cost).packet.Covers Y a.trace

attribute [instance] IssueData.sn IssueData.sd

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {charge : ℝ}

/-- Compile the very same placement, including its uncorrected arc rows. -/
def IssueData.framed (v : a.IssueData U₁ lifts i hi P d Y Λ m₀ charge) :
    a.Framed (FractionRing U₁) lifts i hi P d Y where
  frame := v.spread.generic
  delay := v.delay
  scale := one_lt_two.trans_le (P.two w₁.w)
  operands := v.q.fixedPairs v.hη v.room v.cost
  depths := by
    let _ := Fintype.ofFinite P.Label
    exact v.q.fixed_depths v.hη v.room v.cost v.estimates
  slices := v.slices

end PreparedPlan

namespace GateSequence

variable {z₀ : Regime} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {charge : ℝ}

/-- The full family before matching and selection. The spread, lift count, error
alphabet, prescribed time divisor and charge are fixed across all packets. -/
structure IssuedDesign (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
    (H : D.ListOnOpen z A.rate A.field A.exponent) (w : ∀ j, Working (O j)) (z₀ : Regime)
    (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+)
    (Λ : Type) [Fintype Λ] (m₀ : ℕ) (charge : ℝ) where
  lists : ∀ j, PreparedPlan r E B t (w j) z₀
  grows : Tendsto (fun j => (lists j).plan.depth) atTop atTop
  entry : ∀ j i, ∀ hi : (lists j).plan.threshold ≤ i, Accurate r D (lists j).plan.watch i →
    ∀ P : Packet r E D B (O j).W t i (w j).w.q, (∀ a : P.Label, Centre P a H) →
      (lists j).IssueData U₁ lifts i hi P d Y Λ m₀ charge

/-- One issuing sequence for all five tests and all later modes. -/
def IssuedDesign.framed (v : IssuedDesign r E B t d Y H w z₀ U₁ lifts Λ m₀ charge) :
    Framed r E B t d Y H w z₀ (FractionRing U₁) lifts where
  lists := v.lists
  grows := v.grows
  entry j i hi hw P C := (v.entry j i hi hw P C).framed

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
end
