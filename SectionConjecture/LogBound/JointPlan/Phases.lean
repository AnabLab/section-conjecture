import SectionConjecture.LogBound.PhaseTests.Averages
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Angle

/-!
# The common root cover and the boundary circle

Equation (21.1) on one marking, before averaging in
(21.4). Different projections of the same sample may be
correlated.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.Analysis.Harmonic
open Flags Flags.PhaseTests

/-- A projection of the common private angles at one marking.
The initial sampling phase need not be among the used slots. -/
structure Roots (d m : ℕ) where
  slot : Fin m ↪ Fin d
  wind : Fin m → ℕ+
  shift : Circle → Fin m → Circle
  measurable : Measurable shift

variable {d m : ℕ}

/-- Reading the coordinates along an embedding preserves a product of
probability measures. -/
theorem measurePreserving_comp_embedding {ι κ A : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (e : κ ↪ ι) :
    MeasurePreserving (fun x : ι → A => fun k => x (e k))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hf : Measurable fun x : ι → A => fun k => x (e k) :=
    Measurable.of_eval fun k => measurable_pi_apply (e k)
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t : ι → Set A := fun i => {a | ∀ k, e k = i → a ∈ s k}
  have hpre : (fun x : ι → A => fun k => x (e k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, t, Set.mem_ofPred_eq]
    exact ⟨fun h i k hk => hk ▸ h k, fun h k => h (e k) k rfl⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)), Finset.prod_map]
  · refine Finset.prod_congr rfl fun k _ => congrArg μ ?_
    ext a
    exact ⟨fun h => h k rfl, fun h k' hk => e.injective hk ▸ h⟩
  · intro i _ hi
    have : t i = Set.univ := by
      ext a
      simp only [t, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k hk
      exact absurd (hk ▸ Finset.mem_map_of_mem e (Finset.mem_univ k)) hi
    rw [this, measure_univ]

/-- Rescaling the period of an additive circle preserves its Haar probability. -/
theorem measurePreserving_homeomorphAddCircle (p q : ℝ) [hp : Fact (0 < p)] [hq : Fact (0 < q)] :
    MeasurePreserving (AddCircle.homeomorphAddCircle p q hp.out.ne' hq.out.ne')
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  let h := AddCircle.homeomorphAddCircle p q hp.out.ne' hq.out.ne'
  refine ⟨h.continuous.measurable, ?_⟩
  have : (Measure.map h (AddCircle.haarAddCircle : Measure (AddCircle p))).IsAddHaarMeasure :=
    (AddCircle.equivAddCircle p q hp.out.ne' hq.out.ne').isAddHaarMeasure_map _
      h.continuous h.symm.continuous
  have : IsProbabilityMeasure (Measure.map h (AddCircle.haarAddCircle : Measure (AddCircle p))) :=
    (Measure.isProbabilityMeasure_map_iff h.continuous.measurable.aemeasurable).mpr inferInstance
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- `toCircle` carries the Haar probability of the unit additive circle
to `circleMeasure`. -/
theorem measurePreserving_toCircle :
    MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle) AddCircle.haarAddCircle
      circleMeasure := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h2 := measurePreserving_homeomorphAddCircle (2 * Real.pi) (2 * Real.pi)
  have hc : MeasurePreserving AddCircle.homeomorphCircle'
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) circleMeasure := by
    refine ⟨AddCircle.homeomorphCircle'.continuous.measurable, ?_⟩
    calc Measure.map AddCircle.homeomorphCircle' AddCircle.haarAddCircle
        = Measure.map AddCircle.homeomorphCircle' (Measure.map
            (AddCircle.homeomorphAddCircle (2 * Real.pi) (2 * Real.pi) _ _)
            AddCircle.haarAddCircle) := by rw [h2.map_eq]
      _ = circleMeasure := by
        rw [Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable h2.measurable]
        rfl
  convert hc.comp (measurePreserving_homeomorphAddCircle 1 (2 * Real.pi)) using 1
  funext x
  exact (AddCircle.homeomorphCircle_apply one_ne_zero x).symm

/-- The second coordinate is the boundary angle. Translation
of the first coordinates is allowed to depend on this angle. -/
def Roots.read (r : Roots d m) (x : UnitAddTorus (Fin d) × Circle) :
    (Fin m → Circle) × Circle :=
  (fun i => r.shift x.2 i * ((x.1 (r.slot i)).toCircle ^ (r.wind i : ℕ)), x.2)

/-- Section 21.3, (21.1), addendum Proposition `prop:markings`,
and §23.8, item 4. Projection from the common root cover preserves
the joint law with the boundary circle. Use [S] `hue_pow` for
the powers, Haar invariance for the conditional translation, and
the normalization of `AddCircle.toCircle` for the change of variables.
The claim concerns one projection at a time. -/
theorem Roots.preserves (r : Roots d m) :
    MeasurePreserving r.read ((law d).prod circleMeasure)
      ((hue (Fin m)).prod circleMeasure) := by
  -- The powered roots at the used slots have the law `hue`.
  have hg : MeasurePreserving (fun x : UnitAddTorus (Fin d) =>
      fun i => (x (r.slot i)).toCircle ^ (r.wind i : ℕ)) (law d) (hue (Fin m)) :=
    (hue_pow r.wind).comp ((measurePreserving_pi _ _ fun _ => measurePreserving_toCircle).comp
      (measurePreserving_comp_embedding AddCircle.haarAddCircle r.slot))
  -- A translation depending only on the boundary angle keeps the joint law.
  have ht : MeasurePreserving (fun z : Circle × (Fin m → Circle) => (z.1, r.shift z.1 * z.2))
      (circleMeasure.prod (hue (Fin m))) (circleMeasure.prod (hue (Fin m))) :=
    (MeasurePreserving.id circleMeasure).skew_product
      ((r.measurable.comp measurable_fst).mul measurable_snd)
      (Eventually.of_forall fun θ => (measurePreserving_mul_left (hue (Fin m)) (r.shift θ)).map_eq)
  exact Measure.measurePreserving_swap.comp
    (ht.comp (Measure.measurePreserving_swap.comp (hg.prod (MeasurePreserving.id circleMeasure))))

end
end SectionConjecture.LogBound.JointPlan
