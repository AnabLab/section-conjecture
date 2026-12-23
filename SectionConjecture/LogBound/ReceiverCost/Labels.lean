import SectionConjecture.LogBound.ReceiverCost.Event

/-!
# Retaining the alternative when taking one marginal

Proposition 12.1 (`prop:two`) and §23.8. At a fixed alternative the label
is deterministic. Carry it with the receiver, so the later
row can still depend on the alternative.
-/

namespace SectionConjecture.LogBound.ReceiverCost

noncomputable section

open Filter MeasureTheory ProbabilityTheory

variable {I : Type} [MeasurableSpace I]

namespace Event

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (e : Event μ) (i : I)

/-- Prescribe the record on a law marked with the alternative. -/
def tagged : Event ((Measure.dirac i).prod μ) := e.pull measurePreserving_snd

/-- The label does not cost an additional factor. -/
theorem tagged_loss : (e.tagged i).loss = e.loss := e.pull_loss _

/-- Restrictions to a record in this component condition only
the receiver law. -/
theorem tagged_cond :
    ProbabilityTheory.cond ((Measure.dirac i).prod μ) (e.tagged i).sheets.event =
      (Measure.dirac i).prod (ProbabilityTheory.cond μ e.set) := by
  rw [(e.tagged i).same]
  have h : MeasurePreserving Prod.snd ((Measure.dirac i).prod μ) μ := measurePreserving_snd
  simp only [ProbabilityTheory.cond, tagged, pull,
    h.measure_preimage e.measurable.nullMeasurableSet]
  simp only [Measure.prod_smul_right,
    ← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]

end Event

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, MeasurableSpace (X j)]
  {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
  {μ : I → ∀ j, Measure (X j)} [∀ i j, IsProbabilityMeasure (μ i j)]
  (e : ∀ i j, Event (μ i j)) (i : I)

/-- At one alternative draw one complex embedding and all
the requested receiver embeddings. -/
def component : Measure (I × Z × ∀ j, X j) :=
  (Measure.dirac i).prod (ν.prod (Measure.pi fun j =>
    ProbabilityTheory.cond (μ i j) (e i j).set))

/-- Each receiver condition has positive mass. -/
theorem component_prob : IsProbabilityMeasure (component ν e i) := by
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.cond (μ i j) (e i j).set) :=
    fun j => (e i j).prob
  unfold component
  infer_instance

/-- Projection to a single marked receiver only conditions on
that receiver's own event. It retains the shared alternative. -/
theorem component_receiver (j : J) :
    MeasurePreserving (fun x => (x.1, x.2.2 j)) (component ν e i)
      (ProbabilityTheory.cond ((Measure.dirac i).prod (μ i j))
        ((e i j).tagged i).sheets.event) := by
  rw [Event.tagged_cond]
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.cond (μ i j) (e i j).set) :=
    fun j => (e i j).prob
  exact (MeasurePreserving.id _).prod ((measurePreserving_eval _ j).comp measurePreserving_snd)

/-- The complex law is still the prior law. -/
theorem component_complex :
    MeasurePreserving (fun x => (x.1, x.2.1)) (component ν e i) ((Measure.dirac i).prod ν) := by
  have : ∀ j, IsProbabilityMeasure (ProbabilityTheory.cond (μ i j) (e i j).set) :=
    fun j => (e i j).prob
  exact (MeasurePreserving.id _).prod measurePreserving_fst

/-- Every component has the very same unlabelled embedding law. -/
theorem component_base :
    MeasurePreserving (fun x => x.2.1) (component ν e i) ν :=
  measurePreserving_snd.comp (component_complex ν e i)

/-- Before imposing the working event we can read the sampled
alternative from the data sent to the kernel. -/
theorem component_label [MeasurableSingletonClass I] :
    ∀ᵐ x ∂component ν e i, x.1 = i := by
  have h := (measurePreserving_fst (ν := ν)).comp (component_complex ν e i)
  have ht : ∀ᵐ u ∂Measure.dirac i, u = i := ae_eq_dirac id
  exact h.quasiMeasurePreserving.tendsto_ae.eventually ht

/-- All receivers in this draw satisfy their own recorded
condition simultaneously, at the fixed alternative. -/
theorem component_inside :
    ∀ᵐ x ∂component ν e i, ∀ j, x.2.2 j ∈ (e i j).set := by
  apply ae_all_iff.mpr
  intro j
  have h := component_receiver ν e i j
  rw [(Event.tagged _ _).same] at h
  exact h.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_cond_mem ((e i j).tagged i).measurable)

/-- A single cost for the finite list. It is fixed before the
choice of an exponent loss in (12.3). -/
def ceiling (e : ∀ i j, Event (μ i j)) : ℝ :=
  ⨆ a : I × J, (e a.1 a.2).loss

/-- Each marked projection is paid for by this cost. -/
theorem tagged_le [Finite I] (j : J) : ((e i j).tagged i).loss ≤ ceiling e := by
  rw [Event.tagged_loss]
  exact le_ciSup (Finite.bddAbove_range (fun a : I × J => (e a.1 a.2).loss)) (i, j)

omit [MeasurableSpace I] [Fintype J] [∀ i j, IsProbabilityMeasure (μ i j)] in
/-- A uniform estimate for the unmarked events suffices for the
whole list of marked projections, without a sum over requests. -/
theorem ceiling_le [Nonempty I] [Nonempty J] {C : ℝ} (hh : ∀ i j, (e i j).loss ≤ C) :
    ceiling e ≤ C :=
  ciSup_le fun a => hh a.1 a.2

end
end SectionConjecture.LogBound.ReceiverCost
