import SectionConjecture.LogBound.MarkedDraws.Source
import SectionConjecture.LogBound.MarkedSamples.Proximity

/-!
# One marked realization for every request

Proposition 12.1 and (12.4). At a point of the working
event all the local records refer to that point and the
same shift of its division list.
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

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)
  (bad : ∀ b, ℕ → Set (v.Point p P.Label (Request (2 * f.π.a) d) b))
  (hm : ∀ b j, MeasurableSet (bad b j))

/-- A property holding in each original component remains true
almost surely under the complex working restriction. -/
theorem retained {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure X) {s : Set X} (hs : MeasurableSet s) {p : X → Prop}
    (hp : ∀ i, ∀ᵐ x ∂μ i, p x) :
    ∀ᵐ x ∂ProbabilityTheory.cond (JointPlan.average μ) s, x ∈ s ∧ p x := by
  refine (ProbabilityTheory.ae_cond_mem hs).and ?_
  refine (ProbabilityTheory.cond_absolutelyContinuous.ae_le) ?_
  apply ae_iff.mpr
  rw [JointPlan.average, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.smul_apply, ae_iff.mp (hp i), smul_zero]

/-- All requested event predicates follow, using the alternative
read directly from the joint sample. -/
theorem retained_component {I J Z : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype J] [MeasurableSpace Z]
    {X : J → Type} [∀ j, MeasurableSpace (X j)]
    (τ : Measure Z) [IsProbabilityMeasure τ]
    {μ : I → ∀ j, Measure (X j)} [∀ i j, IsProbabilityMeasure (μ i j)]
    (e : ∀ i j, Event (μ i j)) {s : Set (I × Z × ∀ j, X j)} (hs : MeasurableSet s) :
    ∀ᵐ x ∂ProbabilityTheory.cond (JointPlan.average (component τ e)) s,
      x ∈ s ∧ ∀ j, x.2.2 j ∈ (e x.1 j).set := by
  refine retained _ hs (p := fun x => ∀ j, x.2.2 j ∈ (e x.1 j).set) ?_
  intro i
  filter_upwards [component_inside τ e i, component_label τ e i] with x h h'
  rw [h']
  exact h

/-- The actual complex point lies in the working chart and
all requested records occur above the same marked point and
alternative. -/
def Packet.Valid (x : P.Label × JointSampling.Arch ×
    (Request (2 * f.π.a) d → JointSampling.Receive p)) : Prop :=
  x ∈ working P.point.Z.points P.point.C.sample.s P.readings.shift
      (subq P.point.C.sample.s.L) U₀ (fun _ : Request (2 * f.π.a) d => JointSampling.Receive p) ∧
    ∀ ν, x.2.2 ν ∈ (P.events d x.1 ν).set

/-- Validity on the base law. No independence of the working
event and an individual request is used. -/
theorem Packet.valid : ∀ᵐ x ∂P.baseLaw w d, P.Valid w d x := by
  let τ := lawOver ((subq P.point.C.sample.s.L).comp (algebraMap f.π.F P.point.C.sample.s.L))
  have hτ : IsProbabilityMeasure τ := lawOver_prob _
  let U := working P.point.Z.points P.point.C.sample.s P.readings.shift
    (subq P.point.C.sample.s.L) U₀ (fun _ : Request (2 * f.π.a) d => JointSampling.Receive p)
  have hU : MeasurableSet U := measurable_working P.point.Z.points P.point.C.sample.s
    P.readings.shift (subq P.point.C.sample.s.L)
  exact retained_component τ (P.events d) hU

end
end SectionConjecture.LogBound.MarkedDraws
