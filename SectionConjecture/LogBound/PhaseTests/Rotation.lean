import SectionConjecture.LogBound.PhaseTests.Averages
import SectionConjecture.LogBound.PhaseTests.Translation

/-!
# From one translation to averages at every starting phase

Lemma 23.2 (`lem:orbit`), first paragraph of the proof. The character
calculation works on every initial segment, without selecting a
subsequence that depends on the continuous test.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

variable {d : ℕ}

private theorem character (m : Fin d → ℤ) (v : UnitAddTorus (Fin d)) (n : ℕ) :
    mFourier m (n • v) = (mFourier m v) ^ n := by
  induction n with
  | zero => simp [mFourier]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
      AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem geometric {z : ℂ} (hz : ‖z‖ = 1) (h : z ≠ 1) :
    Tendsto (fun N : ℕ => (∑ i : Fin N, z ^ i.val) / (N : ℂ)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))
  intro N
  rw [sub_zero, Fin.sum_univ_eq_sum_range (fun i => z ^ i), geom_sum_eq h, norm_div,
    norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow, hz, one_pow, norm_one]; norm_num)

/-- A translation preserving the sampling law, with convergence for
every continuous real test and every starting point. -/
theorem rotation (d : ℕ) :
    ∃ v : UnitAddTorus (Fin d),
      MeasurePreserving (fun w => w + v) (law d) (law d) ∧ Averages v := by
  obtain ⟨v, hv⟩ := exists_nonresonant d
  refine ⟨v, measurePreserving_add_right (law d) v, of_characters ?_⟩
  intro m hm
  simp_rw [character]
  exact geometric (by simp [mFourier, fourier_apply, norm_prod]) (hv m hm)

end

end SectionConjecture.LogBound.Flags.PhaseTests
