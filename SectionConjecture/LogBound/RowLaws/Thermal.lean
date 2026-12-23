import SectionConjecture.LogBound.RowLaws.Copy
import SectionConjecture.LogBound.RowLaws.Original
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate

/-!
# Price laws for the local comparisons

Section 23.8, (23.1)–(23.3) and [S], lines 4276–4339. The
original moments for both kinds of observation use sheets of a
single adelic law. The receiver charges can have any positive
magnitudes.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory JointPlan
open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw OAI.Analysis.Harmonic

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  (r : Roof F Set.univ) {I : Type} [MeasurableSpace I] (i : I)
  {T : Type} [MeasurableSpace T] (m : Measure T) [IsProbabilityMeasure m]
  {t : ℝ} (ht : 0 < t)

/-- The complex kernel on the tagged embeddings. -/
abbrev atInfinity (I : Type) [MeasurableSpace I] :=
  Kernel.prodMkLeft I (encode ((r.sheet t ht).law none trivial))

/-- The complex original observation has the law used by the
archimedean comparison, for each angular projection separately. -/
theorem palette {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ)
    [IsProbabilityMeasure θ] {J : Type} [Fintype J] {g : Θ × T → J → Circle}
    (hg : MeasurePreserving g (θ.prod m) (hue J)) :
    MeasurePreserving (fun z =>
      ((z.1.1.2, decode (Warm none t) z.1.2.2), g (z.1.2.1, z.2)))
      (JointPlan.extend ((Measure.dirac i).prod (sky F none))
        (Kernel.const _ θ ×ₖ atInfinity r ht I) m)
      (((r.sheet t ht).joint none trivial).prod (hue J)) := by
  let K := (r.sheet t ht).law none trivial
  have hK : IsMarkovKernel K := Sheet.markov _ _ _
  have hm : IsProbabilityMeasure (sky F none) := instIsProbabilityMeasureRingHomCompletedAtSky _
  have hp := complex i (sky F none) m θ (encode K) hg
  exact ((RowLaws.joint K (sky F none)).prod (MeasurePreserving.id (hue J))).comp hp

variable (v : RPlace) {Λ : Type} {w : Λ → ℝ} (hw : ∀ a, 0 < w a)

/-- One receiver with all of its cloud exponents. -/
abbrev atPlace (I : Type) [MeasurableSpace I] :=
  let K := fun j => (r.sheet (w j) (hw j)).law v trivial
  let _ : ∀ j, IsMarkovKernel (K j) := fun _ => Sheet.markov _ _ _
  levels (fun a => encode (K a)) I

/-- At any one retained level this is exactly the embedding
and price law used for the local tests at that place. -/
theorem slip (a : Λ) :
    MeasurePreserving (fun z => (z.1.1.2, decode (Warm v (w a)) (z.1.2 a)))
      (JointPlan.extend ((Measure.dirac i).prod (sky F v)) (atPlace r v hw I) m)
      ((r.sheet (w a) (hw a)).joint v trivial) := by
  let K := fun j => (r.sheet (w j) (hw j)).law v trivial
  have hK : ∀ j, IsMarkovKernel (K j) := fun _ => Sheet.markov _ _ _
  have hm : IsProbabilityMeasure (sky F v) := instIsProbabilityMeasureRingHomCompletedAtSky _
  have hp := receiver i (sky F v) m (fun j => encode (K j)) a
  exact (RowLaws.joint (K a) (sky F v)).comp hp

/-- The ordinary complex parameter is a probability kernel. -/
theorem infinity_markov : IsMarkovKernel (atInfinity r ht I) := by
  have : IsMarkovKernel ((r.sheet t ht).law none trivial) := Sheet.markov _ _ _
  unfold atInfinity
  infer_instance

/-- All local levels form one probability kernel at each
receiver, even if there are no levels. -/
theorem place_markov : IsMarkovKernel (atPlace r v hw I) := by
  unfold atPlace
  infer_instance

end
end SectionConjecture.LogBound.RowLaws
