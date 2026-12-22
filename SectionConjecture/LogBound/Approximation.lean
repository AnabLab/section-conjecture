import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.AlgebraicApproximation
import OAI.Analysis.UltrametricPolynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Retaining algebraic relations in the approximating tuple

We use the approximation theorem in the Lean source of S,
Approximation/AlgebraicApproximation.lean, line 545. This provides a
nearby algebraic tuple over a fixed subtuple and bounds on polynomial
values. The later density assertion for arbitrary covers is separate.
-/

open Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

namespace SectionConjecture.LogBound.Approximation

variable {p m : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}
  {idx : Fin m → ι}

variable (f : Family x idx)

theorem scale_tendsto : Tendsto (fun n => (f.k n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp f.scales

theorem close (n : ℕ) (i : ι) :
    dist (f.w n i) (x i) ≤ Real.exp (-(f.k n : ℝ)) := by
  refine (dist_le_pi_dist _ _ i).trans ((f.sheet n).close.trans ?_)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hk : (1 : ℝ) < f.k n := by exact_mod_cast f.k_large n
  exact (Real.rpow_one (f.k n : ℝ)).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hk.le (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) f.hξ.1.le)))

theorem norm_le_one (hx : ∀ i, ‖x i‖ ≤ 1) (n : ℕ) (i : ι) : ‖f.w n i‖ ≤ 1 := by
  rw [← dist_zero_right]
  refine (dist_triangle_max _ (x i) _).trans (max_le ((close f n i).trans ?_) ?_)
  · exact Real.exp_le_one_iff.mpr (by simp)
  · simpa using hx i

/-- The quantitative gap in S, Lean Approximation/ApproximationFamilies.lean,
lines 40–46, implies exact vanishing at the centre. -/
theorem gap_zero (n : ℕ) (P : MvPolynomial ι ℤ)
    (hd : (P.totalDegree : ℝ) ≤ (f.k n : ℝ) ^ f.ξ)
    (hc : ∀ j, ‖P.coeff j‖ ≤ Real.exp ((f.k n : ℝ) ^ f.ξ))
    (h : ‖aeval (f.w n) P‖ ≤ Real.exp (-(f.k n : ℝ))) :
    aeval (f.w n) P = 0 := by
  by_contra hn
  have hgap := (f.sheet n).gap P hd hc hn
  apply (hgap.trans h).not_gt
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  have hk : (1 : ℝ) < f.k n := by exact_mod_cast f.k_large n
  exact (Real.rpow_lt_rpow_of_exponent_lt hk (sub_lt_self 1 f.hξ.1)).trans_eq
    (Real.rpow_one _)

/-- Fixed integer equations and inequations persist along the same sequence.
This is the transfer in §11 (`sec:kummer2`) at the distinguished centre. -/
theorem locus (hx : ∀ i, ‖x i‖ ≤ 1) (P : MvPolynomial ι ℤ) :
    ∀ᶠ n in atTop, aeval (f.w n) P = 0 ↔ aeval x P = 0 := by
  have he (n : ℕ) :
      ‖aeval (f.w n) P - aeval x P‖ ≤ Real.exp (-(f.k n : ℝ)) :=
    (OAI.Analysis.norm_aeval_le_one_and_norm_sub_aeval_le P
      (norm_le_one f hx n) hx (Real.exp_pos _).le
      (by simpa only [dist_eq_norm] using close f n)).2
  by_cases hz : aeval x P = 0
  · obtain ⟨B, hB⟩ := (P.support.finite_toSet.image (fun j => ‖P.coeff j‖)).bddAbove
    have hg := (tendsto_rpow_atTop f.hξ.1).comp (scale_tendsto f)
    filter_upwards [hg.eventually (eventually_ge_atTop (P.totalDegree : ℝ)),
      hg.eventually (eventually_ge_atTop B)] with n hd hb
    refine iff_of_true (gap_zero f n P hd ?_ (by simpa [hz] using he n)) hz
    intro j
    by_cases hj : P.coeff j = 0
    · simpa [hj] using (Real.exp_pos ((f.k n : ℝ) ^ f.ξ)).le
    exact ((hB ⟨j, mem_support_iff.mpr hj, rfl⟩).trans hb).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  · have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (scale_tendsto f)
    filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with n hn
    refine iff_of_false (fun h => ?_) hz
    exact (not_le_of_gt hn) (by simpa [h] using he n)

/-- A *single* cutoff works for the entire defining ideal. The analogous
assertion with an equality of ideals does not follow from pointwise
transfer, so we only use inclusion in this direction. -/
theorem relations (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∀ᶠ n in atTop, RingHom.ker (aeval (R := ℤ) x) ≤ RingHom.ker (aeval (f.w n)) := by
  let I := RingHom.ker (aeval (R := ℤ) x)
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing I
  change Ideal.span (s : Set (MvPolynomial ι ℤ)) = I at hs
  have h : ∀ᶠ n in atTop, ∀ P ∈ s, aeval (f.w n) P = 0 ↔ aeval x P = 0 :=
    (eventually_all_finset s).mpr fun P _ => locus f hx P
  filter_upwards [h] with n hn
  change I ≤ _
  rw [← hs, Ideal.span_le]
  intro P hP
  refine RingHom.mem_ker.mpr ((hn P hP).mpr ?_)
  apply RingHom.mem_ker.mp
  change P ∈ I
  rw [← hs]
  exact Ideal.subset_span hP

end SectionConjecture.LogBound.Approximation
