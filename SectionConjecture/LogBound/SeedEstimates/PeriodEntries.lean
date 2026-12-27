import SectionConjecture.LogBound.SeedEstimates.VertexPlays

/-!
# Uniform entry bounds in a finite diagram

Use ordinary complex matrices. Closure under products, block sums
and constant matrices includes the zero-dimensional cases.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries Matrix.Norms.Elementwise

variable {P I J L : Type} {W : Set P}

def EntriesBounded (W : Set P) (A : P → Matrix I J ℂ) : Prop :=
  ∃ c : ℝ, ∀ p ∈ W, ∀ i j, ‖A p i j‖ ≤ c

namespace EntriesBounded

theorem const [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    EntriesBounded W (fun _ => A) :=
  ⟨‖A‖, fun _ _ _ _ => Matrix.norm_entry_le_entrywise_sup_norm _⟩

theorem of_compact [TopologicalSpace P] [Fintype I] [Fintype J] {A : P → Matrix I J ℂ}
    (hw : IsCompact W) (h : ContinuousOn A W) : EntriesBounded W A := by
  obtain ⟨c, bound⟩ := hw.exists_bound_of_continuousOn h
  exact ⟨c, fun p hp _ _ => (Matrix.norm_entry_le_entrywise_sup_norm _).trans (bound p hp)⟩

theorem mul [Fintype J] {A : P → Matrix I J ℂ} {B : P → Matrix J L ℂ}
    (a : EntriesBounded W A) (b : EntriesBounded W B) :
    EntriesBounded W (fun p => A p * B p) := by
  obtain ⟨c, hc⟩ := a
  obtain ⟨d, hd⟩ := b
  refine ⟨∑ _ : J, c * d, ?_⟩
  intro p hp i k
  change ‖(A p * B p) i k‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc p hp i j) (hd p hp j k) (norm_nonneg _)
    ((norm_nonneg _).trans (hc p hp i j))

theorem congr {A B : P → Matrix I J ℂ} (h : EntriesBounded W A) (e : ∀ p ∈ W, A p = B p) :
    EntriesBounded W B := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun p hp => (e p hp) ▸ hc p hp⟩

end EntriesBounded

variable {i j : FI} {X : P → PointComparison i} {Y : P → PointComparison j}

theorem PeriodBound.split (h : PeriodBound X W) :
    EntriesBounded W (fun p => (X p).P.val) ∧ EntriesBounded W (fun p => (X p).P⁻¹.val) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨⟨c, fun p hp i j => (hc p hp i j).1⟩, ⟨c, fun p hp i j => (hc p hp i j).2⟩⟩

theorem PeriodBound.join (a : EntriesBounded W (fun p => (X p).P.val))
    (b : EntriesBounded W (fun p => (X p).P⁻¹.val)) : PeriodBound X W := by
  obtain ⟨c, hc⟩ := a
  obtain ⟨d, hd⟩ := b
  exact ⟨max c d, fun p hp i j =>
    ⟨(hc p hp i j).trans (le_max_left ..), (hd p hp i j).trans (le_max_right ..)⟩⟩

theorem PeriodBound.sum (a : PeriodBound X W) (b : PeriodBound Y W) :
    PeriodBound (n := FI.of (i.α ⊕ j.α)) (fun p => (X p).sum (Y p)) W := by
  obtain ⟨c, hc⟩ := a
  obtain ⟨d, hd⟩ := b
  refine ⟨max 0 (max c d), ?_⟩
  intro p hp s t
  cases s <;> cases t
  · exact ⟨(hc p hp _ _).1.trans ((le_max_left ..).trans (le_max_right ..)),
      (hc p hp _ _).2.trans ((le_max_left ..).trans (le_max_right ..))⟩
  · change ‖(0 : ℂ)‖ ≤ _ ∧ ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact ⟨le_max_left .., le_max_left ..⟩
  · change ‖(0 : ℂ)‖ ≤ _ ∧ ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact ⟨le_max_left .., le_max_left ..⟩
  · exact ⟨(hd p hp _ _).1.trans ((le_max_right ..).trans (le_max_right ..)),
      (hd p hp _ _).2.trans ((le_max_right ..).trans (le_max_right ..))⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
