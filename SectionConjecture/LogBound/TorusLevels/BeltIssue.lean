import SectionConjecture.LogBound.TorusLevels.BeltPairs
import SectionConjecture.LogBound.TorusLevels.RoleAllocation

/-!
# Direct issue on the two collected H banks

Trchoice 348–425 and trmean 190–222. The two unstruck lists have
separate alphabets. Fix the time and error slots and all shared
slots before choosing the label. The sampling exponent and the
time exponent are those of the issued alternative.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux FullRows SignedSamples
open OperandSheets HSlots MarkedCatalogue

/-- One layout for all labels of a request at this key. -/
structure BeltAxes (Δ : Type) (o n r : ℕ) (a charge : ℝ) where
  layout : Slots Δ o n
  wind : Arc Δ → ℕ+
  shift : Arc Δ → Circle
  ord : Orders
  dep : Depths
  level : r ≤ ord.level
  exponent : dep.a = a
  time : dep.time.val = charge

variable {Δ : Type} [Fintype Δ] {o n r : ℕ} {a charge : ℝ}
    (q : BeltAxes Δ o n r a charge)
    (k σ : ℝ) (V : IntermediateField ℚ qbar) [FiniteDimensional ℚ V]

/-- The prescribed time charge and mesh on this concrete layout. -/
def BeltAxes.allocation : Allocation (o + n) 1 Δ (2 ^ r) k a charge :=
  HSlots.Plan.allocation V (1 : V) IsPrimitiveRoot.one
    (q.layout.extra q.wind q.shift q.ord q.dep k σ)
    ⟨q.ord.step r, (q.ord.step_spec q.level).symm⟩
    (congrArg₂ (fun t e : ℝ => t * k ^ e) q.time q.exponent)

/-- Each actual block carries its own identification with the layout.
In particular the two alphabets can have different cardinalities. -/
def BeltAxes.labels {κ M : ℝ} {hk : 2 ≤ κ} {b j h : ℕ}
    {lead common : GateBlock hk b j h (o + n) M}
    (arc : BlockLabel lead q.ord.arc (q.dep.arc k σ) q.layout.arc q.wind q.shift)
    (inside : BlockLabel common q.ord.common (q.dep.common k σ) q.layout.common
      (q.wind ∘ shared) (q.shift ∘ shared)) :
    (q.allocation k σ V).Labels lead common := by
  have labels := q.layout.labels q.wind q.shift q.ord q.dep k σ V q.level arc inside
  exact ⟨labels.arc, labels.internal⟩

end
end SectionConjecture.LogBound.PriceChange.RoleSlots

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
local instance beltIssueLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance beltIssueDigit : Digit := ⟨2, Nat.prime_two⟩
local instance beltIssueArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {U₁ : Type} [CommRing U₁] [IsDomain U₁] (lifts : ℕ+)
  (hi : a.plan.threshold ≤ i) (P : Packet r E D B U.W t i w₁.w.q)
  (spread : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active) (delay : ℕ → ℕ)
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge η : ℝ}
  (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀]

open PriceChange.RoleSlots

local notation "T₀" =>
  Prescriptions.instructions (FibreTable.prescription (spread.generic.table lifts)) delay
local notation "cal₀" => a.calendar i hi
local notation "step₀" => a.plan.issuedCounts P hi cal₀ T₀
local notation "params₀" => a.plan.params i P
local notation "cost₀" => a.plan.FittedAt P hi cal₀ T₀ η

set_option maxHeartbeats 400000 in
/-- Use the exact fitted pairs in the issuing sequence. The common
bank is registered only at H, using the same envelope and margin. -/
def DirectIssue.ofBelts
    (hη : 0 < η) (room : a.plan.ScoreRoom T₀ η)
    (prices : Placements.Prices a.plan i z₀ (T₀).limit)
    (main : ∀ n j, (step₀).start j ≤ n → ∀ ν y τ, P.Label → cost₀ n j ν y τ)
    (inside : ∀ n j, (step₀).start j ≤ n → ∀ ν y, P.Label → cost₀ n j ν y .H)
    (axes : ∀ n j, (step₀).start j ≤ n →
      ∀ (_ : Request (2 * f.π.a) d) (y : a.plan.Active),
        BeltAxes Δ (params₀).ordinary (params₀).privateDim r₀ y.1.val.val.1 charge)
    (arc : ∀ n j hn ν y ℓ, let q := axes n j hn ν y
      HSlots.BlockLabel ((main n j hn ν y .H ℓ).2.registered T₀ ν y .H).block
        q.ord.arc (q.dep.arc (r.round.k i) y.1.exponent) q.layout.arc q.wind q.shift)
    (common : ∀ n j hn ν y ℓ, let q := axes n j hn ν y
      HSlots.BlockLabel ((inside n j hn ν y ℓ).2.registered T₀ ν y .H).block
        q.ord.common (q.dep.common (r.round.k i) y.1.exponent) q.layout.common
        (q.wind ∘ shared) (q.shift ∘ shared))
    (depths : (beltPairs (g := a.plan) (P := P) (hi := hi) (V := cal₀) (T := T₀)
      hη prices main inside).Depths)
    (slices : (beltPairs (g := a.plan) (P := P) (hi := hi) (V := cal₀) (T := T₀)
      hη prices main inside).packet.Covers Y a.trace) :
    a.DirectIssue U₁ lifts i hi P d Y Δ (2 ^ r₀) charge where
  spread := spread
  delay := delay
  operands := beltPairs (g := a.plan) (P := P) (hi := hi) (V := cal₀) (T := T₀)
    hη prices main inside
  depths := depths
  slices := slices
  η := η
  hη := hη
  room := room
  margin _ _ := rfl
  allocation n j hn ν y := (axes n j hn ν y).allocation (r.round.k i) y.1.exponent V₀
  labels n j hn ν y ℓ := (axes n j hn ν y).labels (r.round.k i) y.1.exponent V₀
    (arc n j hn ν y ℓ) (common n j hn ν y ℓ)

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
