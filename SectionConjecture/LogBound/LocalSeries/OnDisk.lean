import SectionConjecture.LogBound.InverseChart.SmallValue
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# A coefficient estimate on a nonarchimedean disk

Trperiod 779–855. Keep the scale and the coefficient bound separate.
The ultrametric inequality gives a multiplicative estimate without
a factor counting partitions of a multi-index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

noncomputable section

open InverseChart MvPowerSeries Finset

variable {k K J : Type} [Field k] [NormedField K]
  (ψ : k →+* K) (r B : ℝ) (f : MvPowerSeries J k)

/-- Each monomial has norm at most B on the disk of radius r. -/
def OnDisk : Prop := ∀ d, ‖ψ (coeff d f)‖ * r ^ d.degree ≤ B

namespace OnDisk

variable {ψ r B f} {A t : ℝ} {g : MvPowerSeries J k}

theorem nonneg (h : OnDisk ψ r B f) : 0 ≤ B := by
  have h₀ := h 0
  rw [map_zero, pow_zero, mul_one] at h₀
  exact (norm_nonneg _).trans h₀

theorem mono (h : OnDisk ψ r B f) (ht : 0 ≤ t) (hr : t ≤ r) : OnDisk ψ t B f :=
  fun d => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hr _) (norm_nonneg _)).trans (h d)

theorem enlarge (h : OnDisk ψ r B f) (hb : B ≤ A) : OnDisk ψ r A f :=
  fun d => (h d).trans hb

theorem const (a : k) : OnDisk ψ r ‖ψ a‖ (C a : MvPowerSeries J k) := by
  intro d
  by_cases hd : d = 0
  · subst d; simp
  · simp [coeff_C_of_ne_zero hd]

theorem one : OnDisk ψ r 1 (1 : MvPowerSeries J k) := by
  simpa using (const (J := J) (ψ := ψ) (r := r) 1)

variable [IsUltrametricDist K]

theorem add (h : OnDisk ψ r B f) (h' : OnDisk ψ r B g) (hr : 0 ≤ r) :
    OnDisk ψ r B (f + g) := by
  intro d
  rw [map_add, map_add]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg hr d.degree)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr _)]
  exact max_le (h d) (h' d)

theorem mul (h : OnDisk ψ r B f) (h' : OnDisk ψ r A g) (hr : 0 < r) :
    OnDisk ψ r (B * A) (f * g) := by
  classical
  intro d
  rw [coeff_mul, map_sum, ← le_div_iff₀ (pow_pos hr _)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg h.nonneg h'.nonneg) (pow_nonneg hr.le _))
  intro u hu
  rw [le_div_iff₀ (pow_pos hr _), map_mul, norm_mul, ← mem_antidiagonal.mp hu,
    map_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h u.1) (h' u.2) (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) h.nonneg

theorem pow (h : OnDisk ψ r B f) (hr : 0 < r) (n : ℕ) :
    OnDisk ψ r (B ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using (one (ψ := ψ) (J := J) (r := r))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h hr

end OnDisk
end
end SectionConjecture.LogBound.LocalSeries
