import SectionConjecture.LogBound.RowLaws.Projection
import SectionConjecture.LogBound.JointPlan.Cloud
import OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling.JointLaw

/-!
# The original row distributions for the joint experiment

Section 23.8, items 1, 2 and 4. Use the power and slot
projection at each row separately. All scales at the same
receiver use the same embedding.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory JointPlan
open OAI.NumberTheory.Transcendence.VolumeComparison

variable {I X T : Type} [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace T] (i : I) (μ : Measure X) [IsProbabilityMeasure μ]
  (m : Measure T) [IsProbabilityMeasure m]

variable {Λ : Type} {V : Λ → Type} [∀ a, MeasurableSpace (V a)]
  (R : ∀ a, Kernel X (V a)) [∀ a, IsMarkovKernel (R a)]

/-- At each receiver draw the local parameters for all
retained exponents, conditional on that receiver's embedding. -/
abbrev levels (I : Type) [MeasurableSpace I] :=
  Kernel.prodMkLeft I (JointSampling.piKernel R)

/-- Use one receiver at one retained level without charging for
the other exponents, or for the independent phase. -/
theorem receiver (a : Λ) :
    MeasurePreserving (fun z => (z.1.1.2, z.1.2 a))
      (JointPlan.extend ((Measure.dirac i).prod μ) (levels R I) m)
      (μ ⊗ₘ R a) := by
  have hp : MeasurePreserving (fun z => (z.1.2, z.2 a))
      (((Measure.dirac i).prod μ) ⊗ₘ levels R I) (μ ⊗ₘ R a) :=
    project measurePreserving_snd (measurable_pi_apply a)
      (fun x => measurePreserving_eval_infinitePi (fun j => R j x.2) a)
  exact hp.comp measurePreserving_fst

variable {Θ Y U : Type} [MeasurableSpace Θ] [MeasurableSpace Y] [MeasurableSpace U]
  (θ : Measure Θ) [IsProbabilityMeasure θ] (L : Kernel X Y) [IsMarkovKernel L]

/-- An arbitrary row projection of the ordinary and private
angles with the prescribed law can be used at infinity. -/
theorem complex {g : Θ × T → U} {H : Measure U}
    (hg : MeasurePreserving g (θ.prod m) H) :
    MeasurePreserving (fun z => ((z.1.1.2, z.1.2.2), g (z.1.2.1, z.2)))
      (JointPlan.extend ((Measure.dirac i).prod μ)
        (Kernel.const (I × X) θ ×ₖ Kernel.prodMkLeft I L) m)
      ((μ ⊗ₘ L).prod H) := by
  have hp := (arch (μ := μ) (K := L) θ i).prod (MeasurePreserving.id m)
  exact ((MeasurePreserving.id _).prod hg).comp
    ((measurePreserving_prodAssoc _ _ _).comp hp)

end
end SectionConjecture.LogBound.RowLaws
