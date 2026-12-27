import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import SectionConjecture.LogBound.GeneratingLine.Formula

/-! The regular part of a generating line on a disk at the cusp. -/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Formula

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} {c v : ι → E}

/-- The coefficient of the second-order correction to the straight line. -/
def correction (P : Formula c v) (b : ι → ℂ) (w : ℂ) : ι → ℂ :=
  fun i => (aeval w (P.A i) + aeval w P.B * b i) / aeval w P.D

/-- Separate the prescribed first jet from the regular correction. -/
theorem atPoint_eq (P : Formula c v) (b : ι → ℂ) (w : ℂ) :
    P.atPoint b w = b + w • (algebraMap E ℂ ∘ v) + w^2 • P.correction b w := by
  funext i
  simp only [atPoint, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, correction, mul_div_assoc]

/-- The auxiliary point is fixed for all horizontal inputs. -/
theorem atPoint_one (P : Formula c v) (b : ι → ℂ) :
    P.atPoint b 1 = algebraMap E ℂ ∘ c := by
  have h (p : E[X]) : aeval (1 : ℂ) p = algebraMap E ℂ (p.eval 1) := by
    simpa only [map_one] using
      (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : E) p)
  have hd : algebraMap E ℂ (P.D.eval 1) ≠ 0 :=
    (_root_.map_ne_zero _).mpr P.at_one
  funext i
  simp only [atPoint, h, P.aux, P.cancel, map_mul, map_sub, map_neg, one_mul,
    one_pow, Function.comp_apply]
  rw [← eq_sub_iff_add_eq', div_eq_iff hd]
  ring

/-- The vertical coordinate factors through the normalized unit at zero. -/
theorem atPoint_vertical (P : Formula c v) (b : ι → ℂ) (w : ℂ) (i : ι)
    (hb : b i = 0) (hv : v i = 1) :
    P.atPoint b w i = w * (1 + w * P.correction b w i) := by
  rw [atPoint_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    hb, hv, map_one]
  ring

/-- On a common disk the denominator is nonzero and the correction is
continuous in both arguments, with a uniform bound over a compact family. -/
theorem uniform_chart [Fintype ι] (P : Formula c v) (K : Set (ι → ℂ)) (hK : IsCompact K) :
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      (∀ w : ℂ, ‖w‖ ≤ r → aeval w P.D ≠ 0) ∧
      (∀ b ∈ K, ∀ w : ℂ, ‖w‖ ≤ r → ‖P.correction b w‖ ≤ M) ∧
      ContinuousOn (fun x : (ι → ℂ) × ℂ => P.correction x.1 x.2)
        (Set.univ ×ˢ Metric.closedBall (0 : ℂ) r) := by
  have hz : aeval (0 : ℂ) P.D ≠ 0 := by
    have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (0 : E) P.D
    rw [map_zero] at h
    rw [h]
    exact (_root_.map_ne_zero _).mpr P.at_zero
  obtain ⟨r, hr, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (P.D.continuousAt_aeval.eventually_ne hz)
  have cont : ContinuousOn (fun x : (ι → ℂ) × ℂ => P.correction x.1 x.2)
      (Set.univ ×ˢ Metric.closedBall (0 : ℂ) r) := by
    refine continuousOn_pi.mpr fun i => ?_
    simp only [correction]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hx => hD hx.2)
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) r)).exists_bound_of_continuousOn
    (cont.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _)))
  refine ⟨r, max 0 M, hr, le_max_left _ _, ?_, ?_, cont⟩
  · intro w hw
    exact hD (by simpa [Metric.mem_closedBall] using hw)
  · intro b hb w hw
    exact (hM (b, w) ⟨hb, by simpa [Metric.mem_closedBall] using hw⟩).trans (le_max_right _ _)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Formula
