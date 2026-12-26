import SectionConjecture.LogBound.TorusLevels.PacketBlocks

/-!
# The two thresholds before choosing the gates

Proof-PrescribedRows §§3, 6–7 and trchoice 348–360, 396–405.
Delay the packet once for the trace estimate and the common
sampling regime. Increase the coefficient in the envelope once.
This preserves the temperature positions, strikes and capacity.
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
variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProgramModes

variable {U : Opens D} {w : Working U} {z₀ : Regime}

/-- The two bounds at a fixed working open, before the choice of
the terms, labels and centres. -/
structure PreparedPlan (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t : ℕ) {U : Opens D} (w : Working U) (z₀ : Regime) where
  plan : PricePlan r E B t w
  trace : TraceBounds f.π.a
  constant : ℝ
  bound : constant ≤ plan.env.C
  ready : ∀ i, plan.threshold ≤ i → trace.Ready w.w r E D B U.W t i constant
  calendar : ∀ i, plan.threshold ≤ i → Calendars r.window.toBand plan.depth (r.round.k i) z₀

namespace PricePlan

variable (g : PricePlan r E B t w)

/-- Only the start and the logarithmic coefficient change. -/
def delayFor (I : ℕ) (C : ℝ) : PricePlan r E B t w :=
  { g with delay := max g.delay I
           env := { g.env with C := max g.env.C C
                               nonneg := g.env.nonneg.trans (le_max_left _ _) } }

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Any prescribed list can be prepared without changing its
arithmetic instructions. The new thresholds depend on the working
open and on the two previously chosen systems of bounds. -/
theorem prepare (b₀ : TraceBounds f.π.a) (hz : 1 - r.window.δ / 2 ≤ z₀.βmax) :
    ∃ a : PreparedPlan r E B t w z₀, a.trace = b₀ ∧
      ∃ I C, a.plan = g.delayFor I C := by
  obtain ⟨C, I, _, ht⟩ := trace_thresholds (E := E) (B := B) w r b₀ t
  obtain ⟨J, hJ⟩ := calendar_threshold r z₀ hz
  let g' := g.delayFor (max I J) C
  have hd : max I J ≤ g'.delay := le_max_right _ _
  exact ⟨⟨g', b₀, C, le_max_right _ _, ht g' ((le_max_left _ _).trans hd),
    fun i hi => (hJ i ((le_max_right _ _).trans (hd.trans
      ((le_max_right _ _).trans hi))) g'.depth).some⟩, rfl, max I J, C, rfl⟩

end PricePlan

namespace PreparedPlan

variable (a : PreparedPlan r E B t w z₀)

/-- Gate data at one packet before issuing its signed tables. -/
structure Entries (i : ℕ) (hi : a.plan.threshold ≤ i)
    (P : Packet r E D B U.W t i w.w.q) (d : ℕ) (Y : Roof qbar Set.univ) where
  terms : ProgramTerms (2 * f.π.a) d a.plan.Active
  blocks : a.plan.PacketBlocks P hi (a.calendar i hi) terms
  depths : blocks.Depths
  slices : blocks.Covers Y a.trace

variable (H) in
/-- All the choices are made at the original centres. -/
abbrev Family (d : ℕ) (Y : Roof qbar Set.univ) :=
  ∀ i, ∀ hi : a.plan.threshold ≤ i, Accurate r D a.plan.watch i →
    ∀ P : Packet r E D B U.W t i w.w.q, (∀ l : P.Label, Centre P l H) →
      a.Entries i hi P d Y

variable (L hv he place pair)

/-- Price the actual signed tables, including the complex H
trace and the pointwise cost, in the order used for selection. -/
def catalogue (b : a.Family H d Y) : a.plan.Catalogue L hv place pair he d :=
  PricePlan.ofGates L hv place pair he a.ready a.bound fun i hi h P C =>
    let e := b i hi h P C
    e.blocks.packet e.slices e.depths

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
