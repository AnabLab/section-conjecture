import SectionConjecture.LogBound.Gauss

/-!
# Dyadic scales for the approximation on split sheets

The Lean approximation theorem chooses integer scales. For the natural
language input from S we pass to the largest dyadic scale below each
one and retain a uniform arbitrary-degree bound.
-/

open Filter Metric MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

namespace SectionConjecture.LogBound.Approximation

def dyadic (n : ℕ) : ℕ := 2 ^ n.log2

theorem dyadic_le {n : ℕ} (hn : n ≠ 0) : dyadic n ≤ n := Nat.log2_self_le hn

theorem lt_twice_dyadic (n : ℕ) : n < 2 * dyadic n := by
  simpa only [dyadic, pow_succ'] using (Nat.lt_log2_self (n := n))

theorem dyadic_tendsto : Tendsto dyadic atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (2*i)] with n hn
  have := lt_twice_dyadic n
  omega

variable {p m : ℕ} [Fact p.Prime] {a : Fin m → ℂ_[p]}

theorem BallBound.rescale {k K δ : ℝ} (hb : BallBound a k δ) (hδ : 0 < δ)
    (hδ' : δ < 1) (hK : 1 ≤ K) (hl : K ≤ k) (hu : k ≤ 2 * K)
    (hsize : 2 ^ (1 - δ) ≤ K ^ (δ / 2)) : BallBound a K (δ / 2) := by
  have h0 : 0 < K := zero_lt_one.trans_le hK
  have hcoeff : K ^ (δ / 2) ≤ k ^ δ :=
    (Real.rpow_le_rpow_of_exponent_le hK (show δ / 2 ≤ δ by linarith)).trans
      (Real.rpow_le_rpow h0.le hl hδ.le)
  have hdecay : k ^ (1 - δ) ≤ K ^ (1 - δ / 2) := by
    refine (Real.rpow_le_rpow (h0.le.trans hl) hu (sub_nonneg.mpr hδ'.le)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h0.le,
      show 1 - δ / 2 = δ / 2 + (1 - δ) by ring, Real.rpow_add h0]
    exact mul_le_mul_of_nonneg_right hsize (by positivity)
  intro d hd P hp hdeg hc
  obtain ⟨s, hs, hval⟩ := hb d hd P hp hdeg fun j =>
    (hc j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcoeff (by positivity)))
  refine ⟨s, closedBall_subset_closedBall (Real.exp_le_exp.mpr (by linarith)) hs, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hdecay (by positivity)))) hval

variable {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} {idx : Fin m → ι}

theorem dyadic_bound (f : Family x idx) :
    ∀ᶠ n in atTop, BallBound (x ∘ idx) (dyadic (f.k n)) (f.ξ / 4 / 2) := by
  have hξ := f.hξ
  have hp : 0 < f.ξ / 4 := by linarith [hξ.1]
  have ht : Tendsto (fun n => (dyadic (f.k n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (dyadic_tendsto.comp f.scales)
  have hg := (tendsto_rpow_atTop (half_pos hp)).comp ht
  filter_upwards [eventually_ball_bound f, ht.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (2 ^ (1 - f.ξ / 4)))] with n hb hK hsize
  have hk : 0 < f.k n := lt_of_lt_of_le (by decide : 0 < 2) (f.k_large n)
  exact hb.rescale hp (by linarith [hξ.2]) hK
    (Nat.cast_le.mpr (dyadic_le hk.ne')) (by exact_mod_cast (lt_twice_dyadic (f.k n)).le) hsize

end SectionConjecture.LogBound.Approximation
