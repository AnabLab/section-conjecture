import SectionConjecture.LogBound.RowMean.Event
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Mass

/-!
# A common good set for the volume and norm bounds

Section 23.4 and [S] `prop:comparison-volume`. Require the
scaled local error of the common majorant to be less than 1/4.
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

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
  (s : GrowthBudget K e) (d : Level) (S : J → ℝ) (A : ℝ)
  {v : RPlace}

/-- A common event using only the majorant, independent of the
marking and window. It tests the offset as well as the slopes. -/
def safe (v : RPlace) (σ : K →+* completedAt v) : Prop :=
  A * s.eta d.lam d.R S v σ < 1 / 4

/-- The good event is measurable under any measurable restriction
of the embedding. -/
theorem measurable {Ω : Type*} [MeasurableSpace Ω] {σ : Ω → (K →+* completedAt v)}
    (h : Measurable σ) :
    MeasurableSet {z | safe s d S A v (σ z)} :=
  (Set.toFinite {z | safe s d S A v z}).measurableSet.preimage h

variable {s d S A}

/-- The strict cutoff simultaneously enforces the [S] good-place
condition, the scaled offset bound and all slope bounds. -/
theorem valid {σ : K →+* completedAt v} (hS : ∀ j, 0 < S j) (ha : 0 ≤ A)
    (h : safe s d S A v σ) :
    s.Good S A v σ ∧ (A * d.lam) * s.b v σ / d.R < 1 / 4 ∧
      ∀ j, A * (s.h v σ j + if v = none then 1 else 0) / S j < 1 / 4 := by
  have h' : A * s.eta d.lam d.R S v σ < 1 / 4 := h
  refine ⟨s.good_of_small d.lam_pos.le d.R_pos.le hS ha (h'.le.trans (by norm_num)), ?_, ?_⟩
  · rw [mul_assoc, mul_div_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (s.b_le_eta (fun j => (hS j).le)) ha) h'
  · intro j
    rw [mul_div_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (s.h_le_eta d.lam_pos.le d.R_pos.le (fun j => (hS j).le) j) ha) h'

/-- Bound all the exceptions at once, with no factor for the
number of evaluated markings or variables. -/
theorem dropped {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → (K →+* completedAt v)} (hσ : MeasurePreserving σ μ (sky K v))
    (hS : ∀ j, 0 < S j) (ha : 0 ≤ A) :
    μ.real {z | safe s d S A v (σ z)}ᶜ ≤ 4 * (A * s.delta d.lam d.R S) := by
  simp only [safe, Set.compl_ofPred, not_lt]
  refine (s.mass_large_eta v d.lam d.R S hσ d.lam_pos.le d.R_pos.le
    (fun j => (hS j).le) ha (show (0 : ℝ) < 1 / 4 by norm_num)).trans ?_
  exact le_of_eq (by ring)


/-- Combine the single discard with the matched comparisons. The
labels can be permutations of the windows and may use different
tests. Only the budget, embedding and signal unit are shared. -/
theorem controlled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {σ : Ω → (K →+* completedAt v)} (hσ : MeasurePreserving σ μ (sky K v))
    (hS : ∀ j, 0 < S j) (ha : 0 ≤ A)
    {n : ℕ} (hn : 0 < n) {f : Fin n → Ω → ℝ} {a : Fin n → ℝ} {N Z : ℝ}
    (h : ∀ i, Tracks μ {z | safe s d S A v (σ z)}
      (f i) (a i) (s.rate d N S A * d.R)) (hz : 0 ≤ Z) :
    Fund μ (cost {z | safe s d S A v (σ z)}
      (fun z => |score d.R (fun i => f i z) - score d.R a|) Z)
      (4 * (A * s.delta d.lam d.R S) + Z * s.rate d N S A) :=
  (matched (measurable s d S A hσ.measurable) (dropped hσ hS ha)
    d.R_pos hn h (fun _ => le_rfl)).bound hz

/-- Absorb the discarded probability in a common multiple of the
comparison rate. This change of constant happens before conditioning. -/
theorem absorb (hS : ∀ j, 0 < S j) (ha : 0 ≤ A) {N Z : ℝ} (hz : 1 ≤ Z) :
    4 * (A * s.delta d.lam d.R S) + Z * s.rate d N S A ≤
      5 * Z * s.rate d N S A := by
  have hd := s.delta_nonneg d.lam_pos.le d.R_pos.le (fun j => (hS j).le)
  have hc : A * s.delta d.lam d.R S ≤ Z * s.rate d N S A := by
    rw [GrowthBudget.rate]
    apply le_trans _ (le_mul_of_one_le_left _ hz)
    · apply le_trans _ (le_mul_of_one_le_left _ (one_le_invoice N))
      · exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (one_div_nonneg.mpr d.k_pos.le)) ha
      · have := d.k_pos
        positivity
    · have := d.k_pos
      have := invoice_pos N
      positivity
  linarith only [hc]

end
end SectionConjecture.LogBound.RowMean
