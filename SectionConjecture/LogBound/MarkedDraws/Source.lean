import SectionConjecture.LogBound.MarkedDraws.Events
import SectionConjecture.LogBound.PeriodBoxes.Assemble

/-!
# The joint law on an actual marked packet

Proposition 12.1 (`prop:two`), §23.8 and addendum Supplement 4.
The sample and reading shift are chosen before the parameters
of the local laws or any subsequence.
-/

namespace SectionConjecture.LogBound.MarkedDraws

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

/-- The receiver embedding law has total mass one. -/
theorem probability (p : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (sky qbar (JointSampling.prime p)) :=
  instIsProbabilityMeasureRingHomCompletedAtSky _

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)
  (bad : ∀ b, ℕ → Set (v.Point p P.Label (Request (2 * f.π.a) d) b))
  (hm : ∀ b j, MeasurableSet (bad b j))

/-- The actual joint distribution at a fixed stage after
conditioning on the complex event, before thermal prices. -/
def Packet.baseLaw : Measure
    (P.Label × JointSampling.Arch × (Request (2 * f.π.a) d → JointSampling.Receive p)) :=
  selected P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) (P.events d) U₀

/-- The depth requirement is already included in the packet. -/
theorem Packet.base_prob : IsProbabilityMeasure (P.baseLaw w d) :=
  w.selected_prob P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) (P.events d) f.π.dim rfl P.large

/-- The thermal experiment, including all requests. -/
def Packet.experiment : Sampling.Model :=
  w.experiment P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) (P.events d) f.π.dim rfl P.large
    (v.auxiliary p P.Label (Request (2 * f.π.a) d) R bad hm)

variable (n : ℕ)

/-- The original distribution giving the selected joint law. -/
def Packet.source : JointPlan.Source (P.experiment w d v R bad hm) n (2 * f.π.a) :=
  w.draw P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) (P.events d) f.π.dim rfl P.large
    (v.auxiliary p P.Label (Request (2 * f.π.a) d) R bad hm) n

/-- The denominator is the one fixed by the box before
choosing the marked point. -/
theorem Packet.width : (P.source w d v R bad hm n).q = w.q := rfl

/-- At infinity the channel uses the whole original law on
the algebraic closure, including the ordinary root circles. -/
def Packet.complex : JointPlan.Channel (P.source w d v R bad hm n) :=
  w.complex P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) (P.events d) f.π.dim rfl P.large
    (v.auxiliary p P.Label (Request (2 * f.π.a) d) R bad hm) n

/-- The complex price is the fixed ground degree. -/
theorem Packet.complex_cost : (P.complex w d v R bad hm n).L = Module.finrank ℚ f.π.F :=
  rfl

variable (ν : Request (2 * f.π.a) d)

/-- A receiver uses its own law above the very same packet,
with the full list of retained thermal parameters. -/
def Packet.receiver : JointPlan.Channel (P.source w d v R bad hm n) :=
  w.localAt P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) (P.events d) f.π.dim rfl P.large
    (v.auxiliary p P.Label (Request (2 * f.π.a) d) R bad hm) n ν

/-- The loss is bounded on this very channel, for every
admissible choice of row exponents and degree loss. -/
theorem Packet.receiver_cost {δ : ℝ} (h : Adequate r E t i δ)
    {α s' : ℝ} (ha : r.window.admits α s') :
    (P.receiver w d v R bad hm n ν).L ≤ RowTests.density (P.input h ha) .common :=
  P.ceiling_le d h ha

end
end SectionConjecture.LogBound.MarkedDraws
