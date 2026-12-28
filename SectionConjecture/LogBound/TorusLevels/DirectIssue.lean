import SectionConjecture.LogBound.TorusLevels.IssuedDesign

/-!
# Issuing collected banks on the same allocations

Trchoice 348–425. A collected gate can already contain its Fourier
pump. Work with its two actual banks, fixing the error and shared
coordinates in the unstruck gate blocks before any trial is selected.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison SignedSamples
open MarkedCatalogue

variable {κ M : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {Λ : Type} {m₀ : ℕ}
    {K α charge : ℝ}

/-- The axis names of a gate block with all of its evaluation data. -/
structure BlockLabel (B : GateBlock hk b j h o M) {I : Type}
    (e : I → ℕ+) (S : I → ℝ) (slot : I → Fin o) (wind : I → ℕ+) (shift : I → Circle) where
  order : I ≃ B.L
  degree (i) : B.e (order i) = e i
  depth (i) : B.S (order i) = S i
  position (i) : B.slot (order i) = slot i
  winding (i) : B.wind (order i) = wind i
  phase (i) : B.shift (order i) = shift i

/-- The lead and internal banks share the full set of ordinary axes.
The extra axes on the lead side are exactly the time and errors. -/
structure Allocation.Labels (a : Allocation o 1 Λ m₀ K α charge)
    (lead common : GateBlock hk b j h o M) where
  arc : BlockLabel lead (Sum.elim a.axes.e a.slots.e) (Sum.elim a.axes.S a.slots.S)
    (Sum.elim a.axes.slot a.slots.slot) (Sum.elim a.axes.wind a.slots.wind)
    (Sum.elim a.axes.shift a.slots.shift)
  internal : BlockLabel common a.slots.e a.slots.S a.slots.slot a.slots.wind a.slots.shift

end SectionConjecture.LogBound.OperandSheets.HSlots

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
local instance directIssueLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance directIssueDigit : Digit := ⟨2, Nat.prime_two⟩
local instance directIssueArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

/-- The two priced operands of the original frame. The outer pumping
order is one, and the moving operand keeps its own internal pump. -/
structure DirectIssue (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+) (i : ℕ)
    (hi : a.plan.threshold ≤ i) (P : Packet r E D B U.W t i w₁.w.q)
    (d : ℕ) (Y : Roof qbar Set.univ) (Λ : Type) [Fintype Λ] (m₀ : ℕ) (charge : ℝ) where
  spread : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active
  delay : ℕ → ℕ
  operands : a.plan.OperandPairs P hi (a.calendar i hi)
    ((spread.generic.table lifts).terms delay (one_lt_two.trans_le (P.two w₁.w)))
  depths : operands.Depths
  slices : operands.packet.Covers Y a.trace
  η : ℝ
  hη : 0 < η
  room : a.plan.ScoreRoom ((spread.generic.table lifts).prescription.instructions delay) η
  margin : ∀ n j, operands.margin n j = Placements.fixedMargin (r.round.k i) η j
  allocation : ∀ n j, (a.plan.issuedCounts P hi (a.calendar i hi)
    ((spread.generic.table lifts).prescription.instructions delay)).start j ≤ n →
      ∀ (_ : Request (2 * f.π.a) d) (y : a.plan.Active),
        HSlots.Allocation ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)
          1 Λ m₀ (r.round.k i) y.1.val.val.1 charge
  labels : ∀ n j hn ν y ℓ, (allocation n j hn ν y).Labels
    (operands.main n j hn ν y .H ℓ).block (operands.internal n j hn ν y ℓ).block

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {charge : ℝ}

/-- Pass on both original banks and the very same depth and slice proofs. -/
def DirectIssue.framed (v : a.DirectIssue U₁ lifts i hi P d Y Λ m₀ charge) :
    a.Framed (FractionRing U₁) lifts i hi P d Y where
  frame := v.spread.generic
  delay := v.delay
  scale := one_lt_two.trans_le (P.two w₁.w)
  operands := v.operands
  depths := v.depths
  slices := v.slices

end PreparedPlan

namespace GateSequence

variable {z₀ : Regime} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {charge : ℝ}

/-- The full family before matching and selection. The spread, lift count, error
alphabet, prescribed time divisor and charge are fixed across all packets. -/
structure DirectDesign (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
    (H : D.ListOnOpen z A.rate A.field A.exponent) (w : ∀ j, Working (O j)) (z₀ : Regime)
    (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+)
    (Λ : Type) [Fintype Λ] (m₀ : ℕ) (charge : ℝ) where
  lists : ∀ j, PreparedPlan r E B t (w j) z₀
  grows : Tendsto (fun j => (lists j).plan.depth) atTop atTop
  entry : ∀ j i, ∀ hi : (lists j).plan.threshold ≤ i, Accurate r D (lists j).plan.watch i →
    ∀ P : Packet r E D B (O j).W t i (w j).w.q, (∀ a : P.Label, Centre P a H) →
      (lists j).DirectIssue U₁ lifts i hi P d Y Λ m₀ charge

/-- One issuing sequence for all five tests and all later modes. -/
def DirectDesign.framed (v : DirectDesign r E B t d Y H w z₀ U₁ lifts Λ m₀ charge) :
    Framed r E B t d Y H w z₀ (FractionRing U₁) lifts where
  lists := v.lists
  grows := v.grows
  entry j i hi hw P C := (v.entry j i hi hw P C).framed

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
end
