import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rank of a specialized analytic family on a disc

Addendum, Proposition `prop:moving` (M3). Every minor above the generic rank is zero
as a formal series. Specializing its coefficients and summing the Taylor series gives
vanishing throughout the original disc, uniformly in the specialization.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Metric
open scoped PowerSeries

variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R]

/-- Taylor expansion commutes with the determinant of an analytic matrix. -/
theorem taylorSeries_det [DecidableEq I] (A : ℂ → Matrix I I ℂ) {x : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) :
    taylorSeries x (fun z => (A z).det) =
      (Matrix.of fun i j => taylorSeries x (fun z => A z i j)).det := by
  let B : Matrix I I (analyticAtSubalgebra x) := Matrix.of fun i j => ⟨_, h i j⟩
  have eq : (fun z => (A z).det) = (B.det : ℂ → ℂ) := by
    funext z
    let ev := (Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp
      (analyticAtSubalgebra x).val.toRingHom
    exact (ev.map_det B).symm
  rw [eq]
  exact (taylorSeriesHom x).map_det B

/-- Entrywise specialization of Taylor coefficients gives the same specialization
of the determinant, including the empty determinant. -/
theorem taylorSeries_det_map [DecidableEq I] (B : Matrix I I R⟦X⟧) (φ : R →+* ℂ)
    (A : ℂ → Matrix I I ℂ) {x : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => A z i j) = PowerSeries.map φ (B i j)) :
    taylorSeries x (fun z => (A z).det) = PowerSeries.map φ B.det := by
  rw [taylorSeries_det A h, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => ht i j)

/-- A vanishing test on the next-size minors gives an upper bound throughout the disc,
even when the specialization to the complex numbers has a kernel. -/
theorem rank_le_of_minor_tests {r : ℝ} (hr : 0 < r) (B : Matrix I J R⟦X⟧)
    {k : ℕ} (h : ∀ (u : Fin (k + 1) → I) (v : Fin (k + 1) → J),
      (B.submatrix u v).det = 0)
    (φ : R →+* ℂ) (A : ℂ → Matrix I J ℂ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball 0 r))
    (ht : ∀ i j, taylorSeries 0 (fun z => A z i j) = PowerSeries.map φ (B i j))
    {s : ℂ} (hs : ‖s‖ < r) : (A s).rank ≤ k := by
  by_contra! high
  obtain ⟨u, v, huv⟩ := ((A s).le_rank_iff_minor (k + 1)).mp high
  apply huv
  have ht' := taylorSeries_det_map (B.submatrix u v) φ (fun z => (A z).submatrix u v)
    (fun i j => (hA (u i) (v j)).analyticAt (ball_mem_nhds 0 hr)) (fun i j => ht (u i) (v j))
  rw [h u v, map_zero] at ht'
  have he : DifferentiableOn ℂ (fun z => ((A z).submatrix u v).det) (ball 0 r) := by
    intro z hz
    exact (differentiableAt_det (A := fun z => (A z).submatrix u v) fun i j =>
      (hA (u i) (v j)).differentiableAt (isOpen_ball.mem_nhds hz)).differentiableWithinAt
  have hs' := hasSum_taylorSeries he (mem_ball_zero_iff.mpr hs)
  rw [ht'] at hs'
  simpa using hs'.tsum_eq.symm

/-- A generic rank bound is valid everywhere on a common disc of holomorphy when
the analytic entries have the prescribed algebraic Taylor coefficients. -/
theorem rank_le_of_taylor [IsDomain R] {r : ℝ} (hr : 0 < r) (B : Matrix I J R⟦X⟧)
    {k : ℕ} (h : (B.map (algebraMap R⟦X⟧ (FractionRing (R⟦X⟧)))).rank ≤ k)
    (φ : R →+* ℂ) (A : ℂ → Matrix I J ℂ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball 0 r))
    (ht : ∀ i j, taylorSeries 0 (fun z => A z i j) = PowerSeries.map φ (B i j))
    {s : ℂ} (hs : ‖s‖ < r) : (A s).rank ≤ k := by
  refine rank_le_of_minor_tests hr B ?_ φ A hA ht hs
  intro u v
  by_contra hn
  apply Nat.not_succ_le_self k
  refine le_trans ((Matrix.le_rank_iff_minor _ (k + 1)).mpr ⟨u, v, ?_⟩) h
  intro hz
  apply hn
  apply IsFractionRing.injective R⟦X⟧ (FractionRing (R⟦X⟧))
  rw [RingHom.map_det, map_zero]
  exact hz

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
