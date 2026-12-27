import SectionConjecture.LogBound.TorusLevels.IssuedDesign
import SectionConjecture.LogBound.TorusSamples.Reserved

/-!
# The actual time and error slots on the issued H programs

Trperiod 854, 978 and Proof-InternalSpecialization §8. Fix the charge at the
time of the rule, before a packet. Use the issued allocation at every label,
including the error axis for every coordinate of the point presentation.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open OperandLetters
open scoped Classical

variable {D : Design} {h o n d : ℕ} [NeZero n] [NeZero d] {Λ : Type} [Fintype Λ]
  {m₀ : ℕ} {K α charge : ℝ} {a : Allocation o d Λ m₀ K α charge}
  {P : HProgram D h o n d} {𝕜 : Type} [NormedField 𝕜] {θ : 𝕜} {rate : ℝ}

/-- The time marking and bounds on all the error depths, indexed by
the embedding that will also enter the local costs of the lead rows. -/
structure Receiver (P : HProgram D h o n d) (a : Allocation o d Λ m₀ K α charge)
    (rate bound : ℝ) (θ : 𝕜) where
  axis : Option Λ ↪ P.arc.L
  shared : P.SharedTime axis m₀ K α rate θ
  orders : ∀ e, P.arc.e (axis e) = a.axes.e e
  depths : ∀ e, P.arc.S (axis e) = a.axes.S e
  errors : ∀ x ∈ Set.range (axis ∘ some), P.arc.S x ≤ bound * K

/-- Use the two expansions of this program, with the rule time on the left
summand. In particular no choice of a subset of the errors is needed. -/
def Expansions.receiver (u : Expansions a P) (hK : 0 < K)
    (hlo : charge < -Real.log ‖θ‖) (hhi : -Real.log ‖θ‖ ≤ charge + 1)
    (hr : 1 ≤ rate) {bound : ℝ} (he : ∀ e, a.axes.S (some e) ≤ bound * K) :
    Receiver P a rate bound θ := by
  rw [u.eqn]
  refine ⟨timeAxes a.axes u.s' u.leaf' u.last u.s u.leaf,
    sharedTime a.axes u.s' u.leaf' u.last u.s u.leaf a.divides hK a.time hlo hhi hr,
    fun _ => rfl, fun _ => rfl, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact he e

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
local instance receiverSlotLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance receiverSlotDigit : Digit := ⟨2, Nat.prime_two⟩
local instance receiverSlotArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open TorusSamples OperandSheets

/-- The time window is independent of all packet choices. -/
structure RuleCharge (θ : ℂ_[p]) where
  value : ℝ
  pos : 0 < value
  lo : value < -Real.log ‖θ‖
  hi : -Real.log ‖θ‖ ≤ value + 1

variable {K₀ : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ}
  (Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R)

/-- Charge the image of the prescribed time, at rate one. -/
def ruleCharge : RuleCharge (algebraMap k ℂ_[p] Q.rule.t.val) :=
  ⟨Q.exists_timeCharge.choose, Q.exists_timeCharge.choose_spec.1,
    Q.exists_timeCharge.choose_spec.2.1, Q.exists_timeCharge.choose_spec.2.2⟩

namespace GateSequence.IssuedDesign

variable {z₀ : Regime} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {m₀ : ℕ} [Fintype σ] [Fintype ρ]
  (c₀ : RuleCharge (algebraMap k ℂ_[p] Q.rule.t.val))
  (v : IssuedDesign r E B t d Y H w z₀ U₁ lifts (Slots σ ρ f.π.a) m₀ c₀.value)

/-- The two upper bounds used in packet specialization. One error exponent
and constant apply to every issued axis at all packets above their thresholds. -/
structure ErrorBounds (ε bound : ℝ) : Prop where
  positive : 0 < ε
  small : ε < 1
  window : ε < r.window.γ / 8
  power : ∀ j i, (v.lists j).plan.threshold ≤ i → bound ≤ (r.round.k i : ℝ) ^ ε
  depth : ∀ j i hi hw P C n l hn ν y e,
    ((v.entry j i hi hw P C).allocation n l hn ν y).axes.S (some e) ≤ bound * r.round.k i

variable {Q c₀ v} {ε bound : ℝ}

/-- Receiver axes for the actual issued H bank at any label. -/
def ErrorBounds.receiver (b₀ : v.ErrorBounds Q c₀ ε bound)
    (j i : ℕ) (hi hw P C n l hn ν y ℓ) :
    let a := v.entry j i hi hw P C
    HSlots.Receiver (a.A.program n l hn ν y ℓ) (a.allocation n l hn ν y) a.cost.growth
      bound (algebraMap k ℂ_[p] Q.rule.t.val) :=
  ((v.entry j i hi hw P C).expansion n l hn ν y ℓ).receiver
    (zero_lt_one.trans (v.entry j i hi hw P C).framed.scale) c₀.lo c₀.hi
    (v.entry j i hi hw P C).cost.one (b₀.depth j i hi hw P C n l hn ν y)

end GateSequence.IssuedDesign
end
end SectionConjecture.LogBound.TorusLevels
end
