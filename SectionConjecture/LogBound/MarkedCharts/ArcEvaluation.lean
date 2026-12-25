import SectionConjecture.LogBound.MarkedCharts.Restrict
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename

/-!
# The truncated arc polynomial at roots of the time and error coordinates

`trperiod.tex` l.848–855 and 981–1009, `trmark.tex` l.127–145. The arc is
the truncated polynomial `∑_{m ≤ n} c_m (X_t^e)^m` in the `e`-th root of the
time coordinate, and the error coordinate enters once, as `X_b^d`, outside the
sum. As a power series in the root variables `I`, renamed into the variables
`J` of the chart along `φ : I ↪ J`, it is absolutely convergent everywhere,
and at a point whose time and error coordinates are roots of `θ` and of `err`
its value is the truncated series in `θ` plus `err`.

* `Sew.mon_extend_single`: the Laurent monomial of a single variable. With
  `sew_monomial` (`Restrict.lean`) this evaluates the terms of the arc.
* `absolute_arc`: the renamed arc is `Absolute` at every point.
* `eval_arc`: its value at roots of `θ` and `err`, also when `err = 0`.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux MvPowerSeries Finset

namespace Sew

variable {J : Type*}

/-- The exponents of a power series are nonnegative. -/
theorem extend_nonneg (n : J →₀ ℕ) (j : J) : 0 ≤ extend J n j :=
  Int.natCast_nonneg (n j)

/-- The Laurent monomial of a single variable. -/
theorem mon_extend_single [Fintype J] {A : Type*} [DivisionCommMonoid A] (z : J → A) (t : J)
    (k : ℕ) : mon z (extend J (Finsupp.single t k)) = z t ^ k := by
  classical
  rw [mon, Fintype.prod_eq_single t fun j hj => ?_]
  · change z t ^ ((Finsupp.single t k t : ℕ) : ℤ) = _
    rw [Finsupp.single_eq_same, zpow_natCast]
  · change z j ^ ((Finsupp.single t k j : ℕ) : ℤ) = 1
    rw [Finsupp.single_eq_of_ne hj, Nat.cast_zero, zpow_zero]

end Sew

open Sew

variable {I J : Type*} [Fintype I] [Fintype J] (φ : I ↪ J) {K : Type*} [Field K]
    {W : Type*} [NormedField W] (σ : K →+* W) (z : J → W) (t b : I) (e d n : ℕ) (c : ℕ → K)

omit [Fintype I] in
/-- One term of the arc is a monomial. -/
theorem arc_term (m : ℕ) :
    (C (c m) * (X t ^ e) ^ m : MvPowerSeries I K) = monomial (Finsupp.single t (e * m)) (c m) := by
  rw [← pow_mul, X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

omit [Fintype J] in
/-- The terms of the renamed arc are absolutely convergent. -/
theorem absolute_arc_term (m : ℕ) :
    Absolute σ (z ∘ φ) (sew I K (C (c m) * (X t ^ e) ^ m)) := by
  rw [arc_term, sew_monomial]
  exact absolute_single _ fun j _ => extend_nonneg _ j

omit [Fintype J] in
/-- The error term of the renamed arc is absolutely convergent. -/
theorem absolute_error : Absolute σ (z ∘ φ) (sew I K (X b ^ d)) := by
  rw [X_pow_eq, sew_monomial]
  exact absolute_single _ fun j _ => extend_nonneg _ j

/-- **The renamed arc is absolutely convergent** at every point. -/
theorem absolute_arc :
    Absolute σ z (rename φ (sew I K
      ((∑ m ∈ range (n + 1), C (c m) * (X t ^ e) ^ m) + X b ^ d))) := by
  rw [absolute_rename, map_add, map_sum]
  exact (absolute_sum _ _ fun m _ => absolute_arc_term φ σ z t e c m).add
    (absolute_error φ σ z b d)

/-- **The value of the renamed arc** at a point whose time and error coordinates are roots of
`θ` and of `err`: the truncated series in `θ` plus `err`. Here `err` may be `0`. -/
theorem eval_arc [CompleteSpace W] {θ err : W} (hθ : z (φ t) ^ e = θ)
    (herr : z (φ b) ^ d = err) :
    eval σ z (rename φ (sew I K
      ((∑ m ∈ range (n + 1), C (c m) * (X t ^ e) ^ m) + X b ^ d))) =
      (∑ m ∈ range (n + 1), σ (c m) * θ ^ m) + err := by
  rw [eval_rename, map_add, map_sum,
    eval_add (absolute_sum _ _ fun m _ => absolute_arc_term φ σ z t e c m)
      (absolute_error φ σ z b d),
    eval_sum _ _ fun m _ => absolute_arc_term φ σ z t e c m]
  congr 1
  · refine sum_congr rfl fun m _ => ?_
    rw [arc_term, sew_monomial, eval_single, mon_extend_single, Function.comp_apply, pow_mul, hθ]
  · rw [X_pow_eq, sew_monomial, eval_single, mon_extend_single, map_one, one_mul,
      Function.comp_apply, herr]

end

end SectionConjecture.LogBound.MarkedCharts
