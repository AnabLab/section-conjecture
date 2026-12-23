import SectionConjecture.LogBound.RowMean.Average

/-!
# A single exceptional set for all markings and windows

Section 23.4, equations (23.1)–(23.3) and §23.8. The extra factor
from restoring a pivot and testing a threshold applies only to
the errors on the retained set.
-/

namespace SectionConjecture.LogBound.RowMean

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : Set Ω}
  {b c R : ℝ} {n : ℕ}

/-- Define a nonnegative test with value one on the entire discarded
set. On the retained set use the prescribed multiplier of the error. -/
def cost (m : Set Ω) (f : Ω → ℝ) (Z : ℝ) (z : Ω) :=
  mᶜ.indicator (fun _ => (1 : ℝ)) z + Z * m.indicator f z

omit [MeasurableSpace Ω] in
/-- A successful test enforces both the common event and the
required bound on its error. -/
theorem passes {f : Ω → ℝ} {Z : ℝ} {z : Ω} :
    cost m f Z z < 1 ↔ z ∈ m ∧ Z * f z < 1 := by
  by_cases h : z ∈ m <;> simp [cost, h]

/-- Unconditioned estimates. The estimate of the discarded mass
is independent of the multiplier used for the retained observations. -/
structure Estimate (μ : Measure Ω) (m : Set Ω) (f : Ω → ℝ) (c b : ℝ) : Prop where
  measurable : MeasurableSet m
  dropped : μ.real mᶜ ≤ c
  kept : Fund μ (m.indicator f) b

variable {f : Ω → ℝ} {Z : ℝ}

/-- Charge the exceptional set only once, regardless of how
many entries have been averaged. -/
theorem Estimate.bound [IsFiniteMeasure μ] (h : Estimate μ m f c b) (hz : 0 ≤ Z) :
    Fund μ (cost m f Z) (c + Z * b) := by
  have hb : Fund μ (mᶜ.indicator fun _ => (1 : ℝ)) c := by
    refine ⟨.of_forall (Set.indicator_nonneg fun _ _ => zero_le_one),
      (integrable_const _).indicator h.measurable.compl, ?_⟩
    rw [integral_indicator h.measurable.compl]
    simpa using h.dropped
  exact hb.add (h.kept.scale hz)

/-- The actual first moment for either matched place. The budget
per term may come from a different row with the same numerical cap. -/
theorem matched [IsFiniteMeasure μ] (hm : MeasurableSet m)
    (hd : μ.real mᶜ ≤ c) (hR : 0 < R) (hn : 0 < n)
    {v : Fin n → Ω → ℝ} {a : Fin n → ℝ} {r : Fin n → ℝ}
    (h : ∀ i, Tracks μ m (v i) (a i) (r i * R)) (hr : ∀ i, r i ≤ b) :
    Estimate μ m (fun z => |score R (fun i => v i z) - score R a|) c b :=
  ⟨hm, hd, averaged hm hR hn fun i =>
    { h i with bound := (h i).bound.trans (mul_le_mul_of_nonneg_right (hr i) hR.le) }⟩

/-- Pointwise positive-part estimate for the arc, even for
nonmeasurable specializations. Only the numerical envelope will
be charged. -/
theorem upper (hR : 0 < R) (hn : 0 < n) {v a : Fin n → ℝ}
    (hb : 0 ≤ b) (h : ∀ i, v i ≤ a i + b * R) :
    max (score R v - score R a) 0 ≤ b := by
  refine max_le ?_ hb
  rw [score, score, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin n, (n : ℝ)⁻¹ * b := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, ← sub_div]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr (by linarith [h i]))
        (by positivity)
    _ = b := by simp [hn.ne']


end
end SectionConjecture.LogBound.RowMean
