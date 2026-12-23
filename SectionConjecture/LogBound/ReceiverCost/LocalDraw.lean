import Mathlib.Probability.Kernel.Composition.MeasureComp
import SectionConjecture.LogBound.Sampling.Experiment

/-!
# Simultaneous sampling of the auxiliary laws

Section 23.8, common arithmetic law. The receiver kernels can
all depend on the same original point. The product is taken
only after that point has been fixed.
-/

namespace SectionConjecture.LogBound.LocalDraw

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace

variable {Ω : Type} [MeasurableSpace Ω] {J : Type} [Fintype J]
  {X : J → Type} [∀ j, MeasurableSpace (X j)]
  (K : ∀ j, Kernel Ω (X j)) [∀ j, IsMarkovKernel (K j)]

/-- The product of the local laws at the prescribed point. -/
def together : Kernel Ω (∀ j, X j) where
  toFun x := Measure.pi fun j => K j x
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun j _ => Kernel.measurable_coe _ (hs j (Set.mem_univ j))

/-- The joint local law has mass one at every point. -/
instance together_markov : IsMarkovKernel (together K) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Measure.pi fun j => K j x)
    infer_instance

/-- Each receiver has its own prescribed conditional law. -/
theorem together_eval (j : J) (x : Ω) :
    MeasurePreserving (Function.eval j) (together K x) (K j x) :=
  measurePreserving_eval _ j

variable {Θ Y : Type} [MeasurableSpace Θ] [MeasurableSpace Y]
  (θ : Measure Θ) [IsProbabilityMeasure θ] (κ : Kernel Ω Y) [IsMarkovKernel κ]

/-- Retain the base, the nonprivate phases and the local draws.
The private torus is added separately. -/
abbrev sample : Kernel Ω (Θ × Ω × Y) :=
  (Kernel.const Ω θ) ×ₖ (Kernel.id ×ₖ κ)

/-- The nonprivate phase can be sampled first, keeping the
same distribution in every cloud. -/
theorem sample_law (μ : Measure Ω) [IsFiniteMeasure μ] :
    (sample θ κ) ∘ₘ μ = θ ⊗ₘ Kernel.const Θ (μ ⊗ₘ κ) := by
  rw [Measure.compProd_const, Measure.compProd_eq_comp_prod]
  refine Measure.ext_prod (fun {s t} hs ht => ?_)
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _), Measure.prod_prod,
    Measure.bind_apply ht (Kernel.aemeasurable _)]
  have he (x : Ω) :
      sample θ κ x (s ×ˢ t) = θ s * (Kernel.id ×ₖ κ) x t := by
    rw [sample, Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod]
  simp_rw [he]
  exact lintegral_const_mul _ (Kernel.measurable_coe _ ht)

/-- Conditional on the original point, take the ordinary
phase and the local variable with their assigned product law. -/
theorem sample_at (x : Ω) :
    MeasurePreserving (fun y => (y.1, y.2.2)) (sample θ κ x) (θ.prod (κ x)) := by
  rw [sample, Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply]
  exact (MeasurePreserving.id _).prod measurePreserving_snd

variable {V U : Type} [MeasurableSpace V] [MeasurableSpace U]

/-- Conditional on x, a projection of the local draw retains
the specified mark π x. The row may still use the common
ordinary phase. -/
theorem marked (x : Ω) {π : Ω → U} (hπ : Measurable π)
    {f : Θ × Y → V} (hf : Measurable f) {μ : Measure V}
    (hp : MeasurePreserving f (θ.prod (κ x)) μ) :
    MeasurePreserving (fun y => (π y.2.1, f (y.1, y.2.2))) (sample θ κ x)
      (μ.map (Prod.mk (π x))) := by
  have ha : MeasurePreserving (Prod.mk x) (κ x) ((Measure.dirac x).prod (κ x)) :=
    ⟨measurable_prodMk_left, (Measure.dirac_prod x).symm⟩
  have hh := (MeasurePreserving.id θ).prod ha
  rw [sample, Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply]
  refine ⟨by fun_prop, ?_⟩
  rw [← hh.map_eq, Measure.map_map (by fun_prop) hh.measurable]
  change (θ.prod (κ x)).map (Prod.mk (π x) ∘ f) = _
  rw [← Measure.map_map measurable_prodMk_left hf, hp.map_eq]

variable {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A]
  {B : J → Type} [∀ j, MeasurableSpace (B j)]
  {π : Ω → Z} (hπ : Measurable π)
  {ρ : ∀ j, Ω → B j} (hρ : ∀ j, Measurable (ρ j))
  (L : Kernel Z A) [IsMarkovKernel L]
  (R : ∀ j, Kernel (B j) (X j)) [∀ j, IsMarkovKernel (R j)]

/-- All local draws conditional on the given embedding data. -/
abbrev family : Kernel Ω (A × ∀ j, X j) :=
  L.comap π hπ ×ₖ together (fun j => (R j).comap (ρ j) (hρ j))

/-- The archimedean local law, with the common ordinary phases
independent of the cloud parameter. -/
theorem arch (x : Ω) :
    MeasurePreserving (fun y => (π y.2.1, y.1, y.2.2.1))
      (sample θ (family hπ hρ L R) x)
      (((Kernel.const Z θ ×ₖ L) (π x)).map (Prod.mk (π x))) := by
  refine marked θ (family hπ hρ L R) x hπ (f := fun y => (y.1, y.2.1)) (by fun_prop) ?_
  rw [family, Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
  exact (MeasurePreserving.id _).prod measurePreserving_fst

/-- The receiver at a given request, retaining the same input
label and embedding but using no other receiver's coordinates. -/
theorem receiver (x : Ω) (j : J) :
    MeasurePreserving (fun y => (ρ j y.2.1, y.2.2.2 j))
      (sample θ (family hπ hρ L R) x)
      ((R j (ρ j x)).map (Prod.mk (ρ j x))) := by
  refine marked θ (family hπ hρ L R) x (hρ j) (f := fun y => y.2.2 j) (by fun_prop) ?_
  rw [family, Kernel.prod_apply]
  have h := together_eval (fun i => (R i).comap (ρ i) (hρ i)) j x
  exact h.comp (measurePreserving_snd.comp measurePreserving_snd)

variable {Y' : ℕ → Type} [∀ b, MeasurableSpace (Y' b)]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (K' : ∀ b, Kernel Ω (Y' b)) [∀ b, IsMarkovKernel (K' b)]
  (d colors : ℕ) (label : ∀ b, Θ × Ω × Y' b → Fin colors)
  (bad : ∀ b, ℕ → Set ((Θ × Ω × Y' b) × UnitAddTorus (Fin d)))
  (meas : ∀ b j, MeasurableSet (bad b j))

/-- Send the same ordinary angles to every cloud. The cloud
data include the full original draw, so the label and all
failure tests have access to it. -/
def model : Sampling.Model where
  Ω := Θ
  μ := θ
  Y b := Ω × Y' b
  κ b := Kernel.const Θ (μ ⊗ₘ K' b)
  d := d
  colors := colors
  label := label
  bad := bad
  measurable := meas

attribute [local instance] Sampling.Model.space Sampling.Model.prob
  Sampling.Model.aux Sampling.Model.markov

/-- This is exactly the law required for the original draws
of the arithmetic plan, before the private angles are added. -/
theorem model_law (b : ℕ) :
    let S := model θ μ K' d colors label bad meas
    (sample θ (K' b)) ∘ₘ μ = S.μ ⊗ₘ S.κ b :=
  sample_law θ _ _

end
end SectionConjecture.LogBound.LocalDraw
