import SectionConjecture.LogBound.MarkedCatalogue.Prescribed

/-!
# The two negative readings of the prescribed H comparison

Lemma 22.4, trmean 190–255 and trchoice 321–349. Read the entire negative
part of the arc row and the matched internal row at the same marked label.
Take the positive part only after averaging each full list.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Puiseux Schanuel.Presentation Volume RowMean Schanuel.ThermalPrice RowLaws

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited Parameters.finite arch_prob frost_prob

/-- Each raw entry of the complex reading is measurable on the unconditioned
space. The colour map uses the slots of that entry. -/
theorem ArchTest.measurable_values {k : ℝ} {hk : 2 ≤ k} {b j : ℕ}
    {a : Suite hk b j} {c : Parameters} (g : ArchTest c a)
    {I : Type} [MeasurableSpace I] (i : I) (r : Roof qbar Set.univ) (u : Fin a.n) :
    Measurable (fun z : Arch c b I => g.values z u) :=
  ((a.T u).measurable_picture a.ι a.e a.S (g.w u) (g.scored u).nonzero).comp
    (colors_law c r b i (g.slots u) (Fintype.equivFin a.J).symm).measurable

end
end SectionConjecture.LogBound.PriceRows

namespace SectionConjecture.LogBound.SignedSamples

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
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

variable {h : ℕ} {q : ℝ}
  (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

/-- The active condition depends just on the marked label and the restriction
of the complex embedding. The two vectors share the label, angles and price. -/
def traceReadings : ScoredTrace.Readings (Arch v n P.Label) h where
  active := {z | accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift
    z.1.1.1 (z.1.1.2.comp (subq P.point.C.sample.s.L))}
  arc z := ((lead z.1.1.1).source v false).values z
  common z := ((internal z.1.1.1).source v false).values z

omit [NumberField f.π.F] in
/-- The working event is measurable on the original complex marginal. -/
theorem traceReadings_active :
    MeasurableSet (traceReadings w P v lead internal).active := by
  let A : Set (P.Label × (P.point.C.sample.s.L →+* ℂ)) :=
    {z | accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1 z.2}
  exact A.toFinite.measurableSet.preimage (measurable_fst.fst.fst.prodMk
    ((EmbeddingLaw.meas_pull (subq P.point.C.sample.s.L)).comp measurable_fst.fst.snd))

private theorem measurable_select {I X : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Finite I] [MeasurableSpace X] (tag : X → I) (ht : Measurable tag)
    (f : I → X → ℝ) (hm : ∀ i, Measurable (f i)) : Measurable (fun x => f (tag x) x) :=
  (measurable_from_prod_countable_right (f := fun z : I × X => f z.1 z.2) hm).comp
    (ht.prodMk measurable_id)

/-- The label may choose a different family of marked rows. -/
theorem MarkedRows.measurable_entry {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Finite I] {κ : ℝ} {hk : 2 ≤ κ} (v : RowLaws.Parameters) (R : Roof qbar Set.univ)
    (rows : I → MarkedRows hk n j h q (v.ordinary + v.privateDim)) (u : Fin h) :
    Measurable (fun z : Arch v n I => ((rows z.1.1.1).source v false).values z u) := by
  exact measurable_select (fun z : Arch v n I => z.1.1.1) measurable_fst.fst.fst
    (fun x z => ((rows x).source v false).values z u) fun x =>
      ((rows x).source v false).measurable_values x R u

omit [NumberField f.π.F] in
/-- No conditioning on a good embedding or on the active event is needed
for measurability of the loss. -/
theorem traceReadings_measurable :
    AEStronglyMeasurable ((traceReadings w P v lead internal).loss (units (P.two w) n j).R)
      (average (archLaw v R n)) :=
  (traceReadings w P v lead internal).measurable _
    (traceReadings_active w P v lead internal)
    (fun u => (MarkedRows.measurable_entry v R lead u).aemeasurable)
    (fun u => (MarkedRows.measurable_entry v R internal u).aemeasurable)

omit [NumberField f.π.F] in
/-- Validity is pointwise at success, with the original label and embedding. -/
theorem traceReadings_valid {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hz : P.Valid w d z.1.1.2) :
    P.atArch w d v z ∈ (traceReadings w P v lead internal).active :=
  hz.1

end
end SectionConjecture.LogBound.SignedSamples
