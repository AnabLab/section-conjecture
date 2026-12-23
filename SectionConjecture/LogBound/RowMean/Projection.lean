import SectionConjecture.LogBound.RowMean.Good

/-!
# Averaging after projecting a shared experiment

Section 23.4, equations (23.1)–(23.2). At matched radii only the
individual laws and the same restricted embedding are needed.
-/

namespace SectionConjecture.LogBound.RowMean

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open VolumeComparison.Puiseux
open scoped EmbeddingLaw

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}

/-- Pull a mean estimate back along a projection with the stated
law. Injectivity of the projection is unnecessary. -/
theorem pull {π : Ω → Ξ} (hp : MeasurePreserving π μ ν) {m : Set Ξ} (hm : MeasurableSet m)
    {f : Ξ → ℝ} {a b : ℝ} (h : Tracks ν m f a b) :
    Tracks μ (π ⁻¹' m) (f ∘ π) a b := by
  have hr := hp.restrict_preimage hm
  refine ⟨?_, hr.integrable_comp_of_integrable h.integrable, ?_⟩
  · convert h.measurable.comp hp.measurable using 1
    ext z
    by_cases hz : π z ∈ m <;> simp [hz]
  · have ha : AEStronglyMeasurable (fun z => |f z - a|) (ν.restrict m) :=
      (h.integrable.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
    have he := integral_map hr.measurable.aemeasurable (f := fun z => |f z - a|)
      (μ := μ.restrict (π ⁻¹' m)) (by rwa [hr.map_eq])
    rw [hr.map_eq] at he
    exact he.symm.trans_le h.bound

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
  {s : GrowthBudget K e} {d : Level} {S : J → ℝ} {A : ℝ} {v : RPlace}

/-- Individual marks may have different projections of the
angular or price data. Equality of their restricted embeddings
ensures all estimates pull back to the same good set. -/
theorem joint [IsFiniteMeasure μ] {σ : Ω → (K →+* completedAt v)}
    {ρ : Ξ → (K →+* completedAt v)} (hρ : MeasurePreserving ρ ν (sky K v))
    (hS : ∀ j, 0 < S j) (ha : 0 ≤ A)
    {n : ℕ} (hn : 0 < n) {π : Fin n → Ω → Ξ} (hp : ∀ j, MeasurePreserving (π j) μ ν)
    (he : ∀ j z, ρ (π j z) = σ z) {f : Fin n → Ξ → ℝ} {a : Fin n → ℝ} {N Z : ℝ}
    (h : ∀ i, Tracks ν {z | safe s d S A v (ρ z)}
      (f i) (a i) (s.rate d N S A * d.R)) (hz : 1 ≤ Z) :
    Fund μ (cost {z | safe s d S A v (σ z)}
      (fun z => |score d.R (fun i => f i (π i z)) - score d.R a|) Z)
      (5 * Z * s.rate d N S A) := by
  have hσ : MeasurePreserving σ μ (sky K v) := by
    rw [show σ = ρ ∘ π ⟨0,hn⟩ from (funext (he ⟨0,hn⟩)).symm]
    exact hρ.comp (hp _)
  refine (controlled (f := fun i => f i ∘ π i) (a := a)
    hσ hS ha hn ?_ (zero_le_one.trans hz)).raise (absorb hS ha hz)
  intro i
  have hpull := pull (hp i) (measurable s d S A hρ.measurable) (h i)
  simpa only [Set.preimage_ofPred_eq, he] using hpull


end
end SectionConjecture.LogBound.RowMean
