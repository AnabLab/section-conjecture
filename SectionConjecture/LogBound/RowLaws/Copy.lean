import SectionConjecture.LogBound.RowLaws.Projection

/-!
# Measurable copies of the local laws

Section 23.8 and [S], lines 4276–4339. The thermal price spaces
in the pinned code are small types in a higher universe. The
arithmetic experiments use small types in the ground universe.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory

variable (V : Type 1) [Small.{0} V] [MeasurableSpace V]

/-- A copy of the parameter space in the universe used for
arithmetic experiments. -/
def Copy (V : Type 1) [Small.{0} V] : Type := Shrink.{0} V

/-- Use the original measurable structure on this copy. -/
instance copySpace : MeasurableSpace (Copy V) :=
  MeasurableSpace.comap (equivShrink.{0} V).symm inferInstance

/-- Recover the original price, with measurable inverse. -/
def decode : Copy V ≃ᵐ V where
  toEquiv := (equivShrink.{0} V).symm
  measurable_toFun := Measurable.of_comap_le le_rfl
  measurable_invFun := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap (equivShrink.{0} V)
      (MeasurableSpace.comap (equivShrink.{0} V).symm inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp, Equiv.symm_comp_self, MeasurableSpace.comap_id]

variable {V} {X : Type} [MeasurableSpace X] (K : Kernel X V) [IsMarkovKernel K]

/-- The same thermal kernel on the copy. -/
def encode : Kernel X (Copy V) :=
  K.map (decode V).symm

/-- Transporting the law leaves total mass one. -/
instance encode_markov : IsMarkovKernel (encode K) :=
  Kernel.IsMarkovKernel.map _ (decode V).symm.measurable

omit [IsMarkovKernel K] in
/-- At every embedding the decoding has the prescribed law. -/
theorem at_point (x : X) : MeasurePreserving (decode V) (encode K x) (K x) := by
  refine (MeasurePreserving.symm (decode V).symm ?_)
  exact ⟨(decode V).symm.measurable, (Kernel.map_apply K (decode V).symm.measurable x).symm⟩

/-- The original joint law of parameter and embedding. -/
theorem joint (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z => (z.1, decode V z.2)) (μ ⊗ₘ encode K) (μ ⊗ₘ K) :=
  project (MeasurePreserving.id _) (decode V).measurable (at_point K)

end
end SectionConjecture.LogBound.RowLaws
