import SectionConjecture.LogBound.SeedEstimates.TaylorRank
import SectionConjecture.LogBound.SeedEstimates.GradedChoice

/-!
# Taylor coefficients under the horizontal map

Addendum, Proposition `prop:moving` (M3). Use the same matrix of series for
every step of the filtration, every order test and every specialization.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Metric
open scoped PowerSeries

variable {I J K R : Type} [Fintype J] [CommRing R]

/-- Taylor coefficients of an image under a map constant on the disc. -/
theorem taylorSeries_image (f : Matrix I J R) (P : Matrix J K R⟦X⟧) (φ : R →+* ℂ)
    (A : ℂ → Matrix J K ℂ) {x : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => A z i j) = PowerSeries.map φ (P i j))
    (i : I) (j : K) :
    taylorSeries x (fun z => (f.map φ * A z) i j) =
      PowerSeries.map φ ((f.map PowerSeries.C * P) i j) := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [taylorSeries_fun_sum, map_sum]
  · exact Finset.sum_congr rfl fun l _ => by
      rw [map_mul, PowerSeries.map_C, taylorSeries_const_mul, ht]
  · exact fun l _ => analyticAt_const.mul (h l j)

/-- The chosen rows and columns may vary while the algebraic image stays fixed. -/
theorem taylorSeries_image_minor (f : Matrix I J R) (P : Matrix J K R⟦X⟧) (φ : R →+* ℂ)
    (A : ℂ → Matrix J K ℂ) {x : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => A z i j) = PowerSeries.map φ (P i j))
    {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → I) (v : ι → K) :
    taylorSeries x (fun z => ((f.map φ * A z).submatrix u v).det) =
      PowerSeries.map φ ((f.map PowerSeries.C * P).submatrix u v).det := by
  refine taylorSeries_det_map _ φ (fun z => (f.map φ * A z).submatrix u v)
    (fun i j => ?_) (fun i j => taylorSeries_image f P φ A h ht (u i) (v j))
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (h l (v j))

namespace GradedChoice

variable {α : Type} {m n : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {φ : α → R →+* ℂ}
    {P : Matrix (Fin m) (Fin m) R⟦X⟧} (q : GradedChoice m n)
    (f : Matrix (Fin n) (Fin m) R)

/-- All ranks in `saturate_of_orders` hold on the original disc, including its centre. -/
theorem rank_fullBlock (tests : q.rankTests d (f.map PowerSeries.C * P))
    {r C : ℝ} (hr : 0 < r) (hb : FrameFamilyBounds W d Φ r C) (hs : HasSeriesFrame W φ P Φ)
    {y : α} (hy : y ∈ W) {s : ℂ} (hz : ‖s‖ < r) (p : ℤ) :
    (fullBlock (f.map (φ y)) Φ d p y s).rank ≤ Fintype.card (StepIx q.e p) := by
  refine rank_le_of_minor_tests hr ((f.map PowerSeries.C * P).submatrix id
    (Subtype.val : StepIx d p → Fin m)) (tests p) (φ y)
    (fullBlock (f.map (φ y)) Φ d p y) ?_ ?_ hz
  · intro i j z hz
    have hd := (hb y hy z (mem_ball_zero_iff.mp hz)).1
    exact (differentiableAt_mul_entry (f.map (φ y)) hd i j.1).differentiableWithinAt
  · exact fun i j => taylorSeries_image f P (φ y) (Φ y)
      (hb.analyticAt hy (by simpa using hr)) (hs y hy) i j.1

/-- The Taylor series used for a projected entry, also for a replaced row. -/
theorem taylorSeries_stepMinor (hs : HasSeriesFrame W φ P Φ)
    {y : α} (hy : y ∈ W) (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0)
    (p : ℤ) (τ : StepIx q.e p → Fin n) :
    taylorSeries 0 (stepMinor (f.map (φ y)) Φ q.e q.σ p τ y) =
      PowerSeries.map (φ y) (q.minorAt (f.map PowerSeries.C * P) p τ) :=
  taylorSeries_image_minor f P (φ y) (Φ y) ha (hs y hy) τ (fun j => q.σ j.1)

/-- Read the coefficients of every step minor from the algebraic tests. -/
theorem coeffAt_stepMinor (hs : HasSeriesFrame W φ P Φ)
    {y : α} (hy : y ∈ W) (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0)
    (p : ℤ) (τ : StepIx q.e p → Fin n) (k : ℕ) :
    coeffAt (stepMinor (f.map (φ y)) Φ q.e q.σ p τ y) k =
      φ y (PowerSeries.coeff k (q.minorAt (f.map PowerSeries.C * P) p τ)) := by
  rw [coeffAt, ← coeff_taylorSeries, q.taylorSeries_stepMinor f hs hy ha, PowerSeries.coeff_map]

/-- Read the coefficients of the full graded minor used on the sampling circle. -/
theorem coeffAt_full (hs : HasSeriesFrame W φ P Φ)
    {y : α} (hy : y ∈ W) (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0) (k : ℕ) :
    coeffAt (fun s => ((f.map (φ y) * Φ y s).submatrix id q.σ).det) k =
      φ y (PowerSeries.coeff k ((f.map PowerSeries.C * P).submatrix id q.σ).det) := by
  rw [coeffAt, ← coeff_taylorSeries, taylorSeries_image_minor f P (φ y) (Φ y) ha (hs y hy),
    PowerSeries.coeff_map]

end GradedChoice

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
