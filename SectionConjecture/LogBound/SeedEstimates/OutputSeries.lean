import SectionConjecture.LogBound.SeedEstimates.ShiftRatio
import SectionConjecture.LogBound.SeedEstimates.TaylorProduct
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Taylor series of the saturated image frame

Addendum, Proposition `prop:moving` (M3). On a punctured germ the entry
of the projected vector satisfies the Cramer identity. After removing
the common vanishing order, this determines its entire Taylor series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open PowerSeries OAI.NumberTheory.Transcendence Filter Topology
open scoped PowerSeries

variable {R α : Type} [CommRing R] {m n : ℕ}

namespace GradedChoice

variable (q : GradedChoice m n) (f : Matrix (Fin n) (Fin m) ℂ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (y : α)

private theorem analytic_stepMinor (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0)
    (p : ℤ) (τ : StepIx q.e p → Fin n) :
    AnalyticAt ℂ (stepMinor f Φ q.e q.σ p τ y) 0 :=
  analyticAt_det (fun z => (stepBlock f Φ q.e q.σ p y z).submatrix τ id) fun i j =>
    analyticAt_matrix_mul (fun _ => f) (Φ y) (fun _ _ => analyticAt_const) ha (τ i) (q.σ j.1)

private def topEntry (i j : Fin n) : ℂ → ℂ :=
  ∑ l : StepIx q.e (q.e j), if q.ρ (q.e j) l = q.v j then
    stepMinor f Φ q.e q.σ (q.e j) (Function.update (q.ρ (q.e j)) l i) y else 0

private theorem topEntry_read (g : Matrix (Fin n) (Fin m) R)
    (P : Matrix (Fin m) (Fin m) R⟦X⟧) {W : Set α} {φ : α → R →+* ℂ}
    (hs : HasSeriesFrame W φ P Φ) (hy : y ∈ W)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => Φ y z i j) 0) (i j : Fin n) :
    AnalyticAt ℂ (q.topEntry (g.map (φ y)) Φ y i j) 0 ∧
      taylorSeries 0 (q.topEntry (g.map (φ y)) Φ y i j) =
        PowerSeries.map (φ y) (q.numeratorAt (g.map PowerSeries.C * P) i j) := by
  have h (l : StepIx q.e (q.e j)) :
      AnalyticAt ℂ (if q.ρ (q.e j) l = q.v j then
        stepMinor (g.map (φ y)) Φ q.e q.σ (q.e j) (Function.update (q.ρ (q.e j)) l i) y else 0) 0 := by
    split
    · exact q.analytic_stepMinor _ _ _ ha _ _
    · exact analyticAt_const
  unfold topEntry numeratorAt
  refine ⟨Finset.analyticAt_sum _ (fun l _ => h l), ?_⟩
  rw [taylorSeries_sum (fun l _ => h l), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hw : q.ρ (q.e j) l = q.v j
  · rw [ite_eq_left hw, ite_eq_left hw]
    exact q.taylorSeries_stepMinor g hs hy ha _ _
  · rw [ite_eq_right hw, ite_eq_right hw, taylorSeries_zero, map_zero]

private theorem topEntry_eq (i j : Fin n) {s : ℂ}
    (hn : stepMinor f Φ q.e q.σ (q.e j) (q.ρ (q.e j)) y s ≠ 0) :
    stepMinor f Φ q.e q.σ (q.e j) (q.ρ (q.e j)) y s *
      Matrix.mulVec (stepProj f Φ q.e q.σ q.ρ (q.e j) y s) (q.vector j) i =
      q.topEntry f Φ y i j s := by
  rw [stepProj_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum, topEntry, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_inv_rows_apply]
  by_cases hw : q.ρ (q.e j) l = q.v j
  · rw [ite_eq_left hw, vector, Pi.single_apply, ite_eq_left hw, mul_one]
    unfold stepMinor at *
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · simp [hw, vector]

private theorem minor_eventually_ne {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (φ : R →+* ℂ)
    {a : ℕ} {D : R⟦X⟧} (h : IsUnit (coeff a D)) (ht : taylorSeries 0 g = PowerSeries.map φ D) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 := by
  refine hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hz
  have hzero := (taylorSeries_eq_zero_iff hg).mpr hz
  have hcoeff := congrArg (coeff a) hzero
  rw [ht, PowerSeries.coeff_map, map_zero] at hcoeff
  exact (h.map φ).ne_zero hcoeff

end GradedChoice

/-- Cramer formula for a germ already produced by N2. In particular no bound on
the order of higher derivatives of the *output* is an input. -/
theorem output_series (q : GradedChoice m n) (d : Fin m → ℤ)
    (f : Matrix (Fin n) (Fin m) R) (P : Matrix (Fin m) (Fin m) R⟦X⟧)
    (tests : q.Tests d (f.map PowerSeries.C * P))
    (W : Set α) (φ : α → R →+* ℂ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hΦ : ∀ y ∈ W, ∀ i j, AnalyticAt ℂ (fun s => Φ y s i j) 0)
    (hΨ : ∀ y ∈ W, ∀ i j, AnalyticAt ℂ (fun s => Ψ y s i j) 0)
    (hs : HasSeriesFrame W φ P Φ)
    (hproj : ∀ y ∈ W, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i j,
       Ψ y s i j =
         Matrix.mulVec (stepProj (f.map (φ y)) Φ q.e q.σ q.ρ (q.e j) y s) (q.vector j) i) :
    HasSeriesFrame W φ (q.output (f.map PowerSeries.C * P)) Ψ := by
  intro y hy i j
  obtain ⟨hu, hN⟩ := q.topEntry_read Φ y f P hs hy (hΦ y hy) i j
  have hv := q.analytic_stepMinor (f.map (φ y)) Φ y (hΦ y hy) (q.e j) (q.ρ (q.e j))
  have hD := q.taylorSeries_stepMinor f hs hy (hΦ y hy) (q.e j) (q.ρ (q.e j))
  refine taylor_regularRatio (φ y) (q.a (q.e j)) _ _ (tests.lead _) ?_ _ _ _ hu hv
    (hΨ y hy i j) hN hD ?_
  · intro k hk
    rw [tests.low _ _ k hk, map_zero]
  · filter_upwards [hproj y hy, GradedChoice.minor_eventually_ne hv (φ y) (tests.lead _) hD]
      with s hp hn
    rw [hp i j]
    exact q.topEntry_eq _ _ _ _ _ hn

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
