import SectionConjecture.LogBound.CatalogueLevels.Assemble

/-!
# Arithmetic data at one list precision

Sections 19 and 23.8. Produce the finite catalogue before the selection of outcomes, scales or amplitudes.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ]
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection OrdinarySamples

variable {d : ℕ} {Y : Roof qbar Set.univ}

open ThermalSamples RowExtension MarkedCatalogue
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds


variable {place : Reverse.Place p} {pair : Pair p Y} {he : e ≤ C₁}
  {V : Opens D} {w : Working V}

/-- All data needed from the finite construction at this depth.
Every eventual packet has an actual table of readings with its
specified signed programs. The two moving-test bounds are for
the original price constants. -/
structure Precision (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (place : Reverse.Place p) (pair : Pair p Y)
    (H : D.ListOnOpen z α K e) (he : e ≤ C₁) {V : Opens D} (w : Working V) where
  order : ℕ
  tolerance : ℝ
  positive : 0 < tolerance
  capacity : ℕ
  env : Envelope
  watch : Finset D.S
  params : ∀ i, Packet r E D B V.W t i w.w.q → Parameters
  threshold : ℕ
  program :
    let _ := place.valuation
    let g := initial r H order he V w watch env
    ∀ i, threshold ≤ i → MarkedLimits.Accurate r D watch i →
      ∀ P : Packet r E D B V.W t i w.w.q, ∀ C : ∀ a : P.Label, Centre P a H,
        Raw (emptyContent (g := g) rfl P d (params i P) Y).level C order pair place.phases
          env capacity

namespace Precision

variable (b₀ : Precision r E B t d place pair H he w)

/-- The working neighborhoods and price constants for the
unthinned experiment, including the ordinary cost. -/
def first : Frame D := initial r H b₀.order he V w b₀.watch b₀.env

/-- The simultaneous experiment, with one ordinary test followed
by all the paid signed comparisons. -/
def frame : Frame D := extendFrame (extendFrame b₀.first 1) b₀.capacity

/-- The actual level on a specified successful packet. Both
the point and the matrix centres are arguments of the program. -/
def level (i : ℕ) (ht : b₀.threshold ≤ i) (hw : MarkedLimits.Accurate r D b₀.watch i)
    (P : Packet r E D B V.W t i w.w.q) (C : ∀ a : P.Label, Centre P a H) :
    Level r E B t d Y b₀.frame.plan i :=
  let _ := place.valuation
  ((b₀.program i ht hw P C).bundle (f₀ := Module.finrank ℚ f.π.F)
    (L := amount r H b₀.order he) rfl).level

/-- The selected catalogue must literally be the one constructed
at this packet, with the same centres that satisfy the frame bound. -/
def Issued (i : ℕ) (v : Level r E B t d Y b₀.frame.plan i)
    (C : ∀ a : v.pkt.Label, Centre v.pkt a H) : Prop :=
  ∃ ht hw, b₀.level i ht hw v.pkt C = v

/-- Both the template conditions and the matrix estimates survive
on the issued catalogue and all its subsequent outcomes. -/
def Verified (i : ℕ) (v : Level r E B t d Y b₀.frame.plan i) : Prop :=
  v.params = b₀.params i v.pkt ∧ Certified v H b₀.order b₀.tolerance pair (b₀.Issued i v)

/-- Install the actual catalogue without weakening the ordinary
centre condition. The threshold is taken before the packet is
chosen, and the program used is the specified one. -/
theorem fill (A : SmallDivision.Patch T ℂ_[p])
    (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r)
    (hw : V.W ⊆ MarkedJets.domain H) :
    Fill r E B t d Y place b₀.frame b₀.Verified := by
  let _ := place.valuation
  refine assemble (g := b₀.first) (M := b₀.capacity) (env := b₀.env)
    A H b₀.order pair rfl hs hr hw he rfl b₀.positive b₀.params b₀.Issued ?_
  filter_upwards [eventually_ge_atTop b₀.threshold] with i ht hi P C
  exact ⟨b₀.program i ht hi P C, ht, hi, rfl⟩

end Precision

end
end SectionConjecture.LogBound.CatalogueLevels
