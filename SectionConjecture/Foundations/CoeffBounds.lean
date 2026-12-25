import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficient bounds for power series over ultrametric rings

Lemmas for the degree induction of Lemma 2.2 (`intnorms.tex`, lines 174–198), the theorem
`PartI.norm_coeff_le_of_norm_coeff_subst_le` of `PartI/TraceEstimates.lean`. Fix `n` and
`ε ≥ 0`. Say that a power series `F` over an ultrametric normed ring has weight `a` when
`X^a ∣ F` and `‖[T^k] F‖ ≤ ε^a` for `k + 1 < n + a`.

* `norm_coeff_mul_le`: weights add under multiplication. A coefficient of `F G` is a sum of
  products `[T^i] F · [T^j] G`, and only those with `i ≥ a` and `j ≥ b` are nonzero.
* `norm_coeff_prod_le`, `norm_coeff_pow_le`: the same for finite products. A series without
  constant term whose coefficients of degree less than `n` have norm at most `ε` has weight one.
  So `‖[T^n] S^I‖ ≤ ε^|I|` when `|I| ≥ 2`.
* `exists_eq_single_of_degree_eq_one`: the exponents of degree one are the `single j 1`.
* `CpExt.norm_mul_pow_le_of_norm_natCast_mul_le`: if `‖m c‖ ≤ 1` in `ℂ_p` with `m ≥ 1`, then
  `‖c‖ (p^{-r})^m ≤ p^{-r}` for `r ≥ 1`, since `v_p(m) ≤ m - 1 ≤ r (m - 1)`.
-/

namespace SectionConjecture

open PowerSeries

section Ultrametric

variable {R : Type*} [NormedCommRing R] {n : ℕ} {ε : ℝ}

/-- The coefficients of `1` have norm at most one. -/
theorem norm_coeff_one_le [NormOneClass R] (k : ℕ) : ‖coeff k (1 : PowerSeries R)‖ ≤ 1 := by
  rw [coeff_one]
  split_ifs <;> simp

/-- **Weights add under multiplication.** If `X^a ∣ F`, `X^b ∣ G`, the coefficients of `F` of
degree `k` with `k + 1 < n + a` have norm at most `ε^a`, and those of `G` of degree `k` with
`k + 1 < n + b` have norm at most `ε^b`, then the coefficients of `F G` of degree `k` with
`k + 1 < n + a + b` have norm at most `ε^(a + b)`. -/
theorem norm_coeff_mul_le [IsUltrametricDist R] (hε : 0 ≤ ε) {F G : PowerSeries R} {a b : ℕ}
    (hF₀ : X ^ a ∣ F) (hF : ∀ k, k + 1 < n + a → ‖coeff k F‖ ≤ ε ^ a)
    (hG₀ : X ^ b ∣ G) (hG : ∀ k, k + 1 < n + b → ‖coeff k G‖ ≤ ε ^ b)
    {k : ℕ} (hk : k + 1 < n + (a + b)) : ‖coeff k (F * G)‖ ≤ ε ^ (a + b) := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hε _) ?_
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  dsimp only
  by_cases hi : i < a
  · rw [X_pow_dvd_iff.mp hF₀ i hi, zero_mul, norm_zero]
    exact pow_nonneg hε _
  by_cases hj : j < b
  · rw [X_pow_dvd_iff.mp hG₀ j hj, mul_zero, norm_zero]
    exact pow_nonneg hε _
  rw [pow_add]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hF i (by omega)) (hG j (by omega)) (norm_nonneg _) (pow_nonneg hε _))

/-- **Weights add over finite products** (`norm_coeff_mul_le`). -/
theorem norm_coeff_prod_le [NormOneClass R] [IsUltrametricDist R] (hε : 0 ≤ ε) {ι : Type*}
    (s : Finset ι) (F : ι → PowerSeries R) (a : ι → ℕ) (hF₀ : ∀ j ∈ s, X ^ a j ∣ F j)
    (hF : ∀ j ∈ s, ∀ k, k + 1 < n + a j → ‖coeff k (F j)‖ ≤ ε ^ a j)
    {k : ℕ} (hk : k + 1 < n + ∑ j ∈ s, a j) :
    ‖coeff k (∏ j ∈ s, F j)‖ ≤ ε ^ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using norm_coeff_one_le k
  | insert j s hj ih =>
    rw [Finset.sum_insert hj] at hk
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hs₀ : ∀ i ∈ s, X ^ a i ∣ F i := fun i hi ↦ hF₀ i (Finset.mem_insert_of_mem hi)
    have hs : ∀ i ∈ s, ∀ k, k + 1 < n + a i → ‖coeff k (F i)‖ ≤ ε ^ a i :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    refine norm_coeff_mul_le hε (hF₀ j (Finset.mem_insert_self j s))
      (hF j (Finset.mem_insert_self j s)) ?_ (fun k hk ↦ ih hs₀ hs hk) hk
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hs₀

/-- **Powers.** If `f` has no constant term and its coefficients of degree less than `n` have
norm at most `ε`, then the coefficients of `f^e` of degree `k` with `k + 1 < n + e` have norm at
most `ε^e` (`norm_coeff_mul_le`). -/
theorem norm_coeff_pow_le [NormOneClass R] [IsUltrametricDist R] (hε : 0 ≤ ε)
    {f : PowerSeries R} (hf₀ : constantCoeff f = 0)
    (hf : ∀ k < n, ‖coeff k f‖ ≤ ε) (e : ℕ) {k : ℕ} (hk : k + 1 < n + e) :
    ‖coeff k (f ^ e)‖ ≤ ε ^ e := by
  induction e generalizing k with
  | zero => simpa using norm_coeff_one_le k
  | succ e ih =>
    rw [pow_succ f e]
    exact norm_coeff_mul_le hε (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf₀) e) (fun k hk ↦ ih hk)
      (by rwa [pow_one, X_dvd_iff]) (fun k hk ↦ by rw [pow_one]; exact hf k (by omega)) hk

end Ultrametric

/-- The exponents of degree one are the `single j 1`. -/
theorem exists_eq_single_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ} (h : d.degree = 1) :
    ∃ j, d = Finsupp.single j 1 := by
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! h₀
    rw [show d = 0 from Finsupp.ext h₀, map_zero] at h
    exact zero_ne_one h
  have hd := Finsupp.single_add_erase j d
  rw [← hd, map_add, Finsupp.degree_single] at h
  have hdj : d j = 1 := by omega
  have h₀ : (d.erase j).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h₀
  exact ⟨j, by rw [← hd, h₀, add_zero, hdj]⟩

namespace CpExt

variable (p : ℕ) [Fact p.Prime]

/-- `v_p(m) ≤ m - 1`: for `m ≥ 1`, the norm of `m` in `ℂ_p` is at least `p^{-(m-1)}`. -/
theorem inv_pow_le_norm_natCast {m : ℕ} (hm : m ≠ 0) : (p : ℝ)⁻¹ ^ (m - 1) ≤ ‖(m : ℂ_[p])‖ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h₁ := PadicComplex.norm_extends' p (m : ℚ_[p])
  simp only [map_natCast, PadicComplex.coe_natCast] at h₁
  rw [h₁, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hm), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, ← inv_pow]
  refine pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.le)) ?_
  have := padicValNat_le_nat_log (p := p) m
  have := Nat.log_lt_self p hm
  omega

/-- If `‖m c‖ ≤ 1` in `ℂ_p` with `m ≥ 1`, then `‖c‖ (p^{-r})^m ≤ p^{-r}` for every `r ≥ 1`:
`‖c‖ ≤ p^{v_p(m)}` and `v_p(m) ≤ m - 1 ≤ r (m - 1)`. -/
theorem norm_mul_pow_le_of_norm_natCast_mul_le {c : ℂ_[p]} {m : ℕ} (hm : m ≠ 0)
    (hc : ‖(m : ℂ_[p]) * c‖ ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    ‖c‖ * ((p : ℝ) ^ (-r)) ^ m ≤ (p : ℝ) ^ (-r) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hε₀ : 0 ≤ (p : ℝ) ^ (-r) := by positivity
  have hε : (p : ℝ) ^ (-r) ≤ (p : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
  have hm' := inv_pow_le_norm_natCast p hm
  rw [norm_mul] at hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  rw [Nat.add_sub_cancel] at hm'
  rw [pow_succ, ← mul_assoc]
  refine mul_le_of_le_one_left hε₀ ?_
  calc ‖c‖ * ((p : ℝ) ^ (-r)) ^ m ≤ ‖c‖ * (p : ℝ)⁻¹ ^ m := by gcongr
    _ ≤ ‖c‖ * ‖((m + 1 : ℕ) : ℂ_[p])‖ := by gcongr
    _ ≤ 1 := by rw [mul_comm]; exact hc

end CpExt

end SectionConjecture
