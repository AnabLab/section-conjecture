import SectionConjecture.LogBound.InternalSheets.Holo
import SectionConjecture.LogBound.MovingGates.ChartChange
import SectionConjecture.LogBound.TraceCharts.PriceCorner
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic

/-!
# Holomorphy along the ordinary displacement

Trmark 309–318 and trmean 217–250. The sigma and cusp samples stay
fixed as the ordinary arguments move from zero to the actual palette.
Convergence at the start rules out poles on the moving coordinates.
The stored slopes give a strictly larger corner for the entire ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Filter Topology Metric InternalSheets MovingGates FullRows
open scoped Classical

variable {J : Type} [Fintype J]

/-- Vary just the ordinary roots, keeping the two private samples. -/
def ordinaryRay (d : Axes J) (z : J → ℂ) (t : ℂ) (j : J) : ℂ :=
  if j ∈ d.free then t * z j else z j

@[simp] theorem ordinaryRay_one (d : Axes J) (z : J → ℂ) : ordinaryRay d z 1 = z := by
  funext j
  simp [ordinaryRay]

variable {K X : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
  {e : J → ℕ+} {φ : K →+* qbar} {s : GrowthBudget K e} {G : Air J qbar X}

/-- The entries of the moving matrix are holomorphic on a disk
containing the full displacement to the phased endpoint. -/
theorem holo_evalM (hG : Stored φ s G) (τ : qbar →+* ℂ) (d : Axes J)
    {S : J → ℝ} (hS : ∀ j, s.h none (τ.comp φ) j < S j) {z : J → ℂ}
    (hz : ∀ j, ‖z j‖ = rad e S j) (h₀ : AbsoluteGate τ (ordinaryRay d z 0) G) :
    ∃ ρ > 1, Holo (ball (0 : ℂ) ρ) fun t => evalM τ (ordinaryRay d z t) G.val := by
  let b := tint e (s.h none (τ.comp φ)) 1
  have hb : AbsoluteGate τ b G := absoluteGate_price_corner hG τ
  have hlt (j : J) : ‖z j‖ < ‖b j‖ := by
    rw [hz, norm_tint, rad, rad, Real.exp_lt_exp, neg_lt_neg_iff]
    exact div_lt_div_of_pos_right (hS j) (by positivity)
  have hm : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ j, r * ‖z j‖ < ‖b j‖ := by
    refine eventually_all.mpr fun j => ?_
    exact (continuousAt_id.mul_const ‖z j‖).eventually
      (gt_mem_nhds (by simpa using hlt j))
  have hi : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hr⟩ := (hi.and (hm.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ, hρ, fun x y t ht => ?_⟩
  have hd : DifferentiableAt ℂ (ordinaryRay d z) t := by
    refine differentiableAt_pi.mpr fun j => ?_
    by_cases hj : j ∈ d.free <;> simp only [ordinaryRay, hj, ↓reduceIte] <;> fun_prop
  refine (((hb.1 x y).holomorphic ?_ ?_).comp t hd).differentiableWithinAt
  · intro j
    by_cases hj : j ∈ d.free
    · rw [ordinaryRay, ite_eq_left hj, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le
        (norm_nonneg _)).trans_lt (hr j)
    · simpa only [ordinaryRay, ite_eq_right hj] using hlt j
  · intro i hi j hj
    apply (h₀.1 x y).regular i hi j
    by_cases h : j ∈ d.free
    · simp [ordinaryRay, h]
    · simpa only [ordinaryRay, ite_eq_right h] using hj

end SectionConjecture.LogBound.TraceCharts
