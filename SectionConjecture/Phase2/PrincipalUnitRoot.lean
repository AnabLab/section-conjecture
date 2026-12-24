import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Binomial

/-!
# Roots of principal units in Banach algebras over `ℚ_[p]`

*The p-adic section conjecture* (6 October 2026), §5, proof of Proposition
`prop:arbitrary-roots`: on a closed collar where `|h| < p^{-D}` with `D > v_p(m) + 1/(p-1)`,
the principal unit `1 + h` has the `m`-th root `exp(m⁻¹ log(1 + h))`. We use the binomial
series instead of the logarithm and the exponential.

Let `A` be a Banach algebra over `ℚ_[p]` and `m > 0`. If `‖h‖ * p ^ (v_p(m) + 1 / (p - 1)) < 1`,
then `1 + h` has an `m`-th root in `A`, namely the binomial series `∑ₖ (1/m choose k) • h ^ k`.

For `r = j / m` with `j : ℕ`, the falling product `∏ i < k, (m * r - m * i)` is a `p`-adic integer,
so `‖(r choose k)‖ * ‖m‖ ^ k * ‖k!‖ ≤ 1`; with Legendre's bound `(p - 1) * v_p(k!) ≤ k`, the `k`-th
term has norm at most `ρ ^ k`, where `ρ = ‖h‖ * p ^ (v_p(m) + 1 / (p - 1))`. The Cauchy product
of these absolutely convergent series and the Chu–Vandermonde identity `Ring.add_choose_eq` give
`(1 + h) ^ (j / m) * (1 + h) ^ (1 / m) = (1 + h) ^ ((j + 1) / m)`, and induction on `j` gives
`((1 + h) ^ (1 / m)) ^ m = (1 + h) ^ 1 = 1 + h`.

## Main statements

* `exists_pow_eq_one_add_and_norm_sub_one_le`: the root `z` exists and `‖z - 1‖ ≤ ρ / (1 - ρ)`.
* `exists_pow_eq_one_add`: the root exists.
-/

namespace SectionConjecture.Phase2

open Finset

section PrincipalUnitRoot

/-- `(descPochhammer ℤ k).smeval r` is the falling product `∏ i < k, (r - i)`. -/
private lemma descPochhammer_smeval_eq_prod {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ i ∈ range k, (r - i) := by
  rw [← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap, descPochhammer_map,
    descPochhammer_eval_eq_prod_range]

variable {p : ℕ} [Fact p.Prime]

/-- Legendre's bound `‖k!‖ ≥ p ^ (-k / (p - 1))`, written multiplicatively. -/
private lemma one_le_norm_factorial_mul (k : ℕ) :
    1 ≤ ‖(k.factorial : ℚ_[p])‖ * ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hv : (padicValNat p k.factorial : ℝ) ≤ 1 / ((p : ℝ) - 1) * k := by
    have h : (p - 1) * padicValNat p k.factorial ≤ k :=
      sub_one_mul_padicValNat_factorial (p := p) k ▸ Nat.sub_le _ _
    have h' : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith), mul_comm, ← h']
    exact_mod_cast h
  rw [Padic.norm_eq_zpow_neg_valuation hk, Padic.valuation_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_intCast, ← Real.rpow_add (by positivity)]
  refine Real.one_le_rpow hp.le ?_
  rw [Int.cast_neg, Int.cast_natCast]
  linarith

/-- If `‖m * r‖ ≤ 1`, then `‖(r choose k)‖ * ‖m‖ ^ k * ‖k!‖ ≤ 1`. -/
private lemma norm_choose_mul_le {m : ℕ} {r : ℚ_[p]} (hr : ‖(m : ℚ_[p]) * r‖ ≤ 1) (k : ℕ) :
    ‖Ring.choose r k‖ * ‖(m : ℚ_[p])‖ ^ k * ‖(k.factorial : ℚ_[p])‖ ≤ 1 := by
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : Ring.choose r k * (k.factorial : ℚ_[p]) = ∏ i ∈ range k, (r - i) := by
    rw [Ring.choose_eq_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hk, one_mul,
      descPochhammer_smeval_eq_prod]
  have h2 : ‖(m : ℚ_[p])‖ ^ k * ‖∏ i ∈ range k, (r - i)‖ ≤ 1 := by
    rw [norm_prod, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    rw [← norm_mul, mul_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr ?_)
    rw [norm_neg, ← Nat.cast_mul]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  calc ‖Ring.choose r k‖ * ‖(m : ℚ_[p])‖ ^ k * ‖(k.factorial : ℚ_[p])‖
      = ‖(m : ℚ_[p])‖ ^ k * ‖Ring.choose r k * (k.factorial : ℚ_[p])‖ := by
        rw [norm_mul]; ring
    _ ≤ 1 := h1 ▸ h2

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]

/-- The binomial series `∑ₖ (r choose k) • h ^ k`, a model for `(1 + h) ^ r`. -/
private noncomputable def binomialSum (h : A) (r : ℚ_[p]) : A :=
  ∑' k, Ring.choose r k • h ^ k

/-- If `‖m * r‖ ≤ 1`, the `k`-th term of `binomialSum h r` has norm at most `ρ ^ k`, where
`ρ = ‖h‖ * p ^ (1 / (p - 1)) / ‖m‖`. -/
private lemma norm_choose_smul_pow_le [NormOneClass A] {m : ℕ} (hm : 0 < m) {r : ℚ_[p]}
    (hr : ‖(m : ℚ_[p]) * r‖ ≤ 1) (h : A) (k : ℕ) :
    ‖Ring.choose r k • h ^ k‖ ≤ (‖h‖ * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) / ‖(m : ℚ_[p])‖) ^ k := by
  have hm' : 0 < ‖(m : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hm.ne')
  have hf : 0 < ‖(k.factorial : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast k.factorial_ne_zero)
  have hc : ‖Ring.choose r k‖ * ‖(m : ℚ_[p])‖ ^ k ≤ ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ k :=
    le_of_mul_le_mul_right ((norm_choose_mul_le hr k).trans
      (mul_comm (‖(k.factorial : ℚ_[p])‖) _ ▸ one_le_norm_factorial_mul k)) hf
  rw [norm_smul, div_pow, mul_pow, le_div_iff₀ (by positivity)]
  calc ‖Ring.choose r k‖ * ‖h ^ k‖ * ‖(m : ℚ_[p])‖ ^ k
      ≤ ‖h‖ ^ k * (‖Ring.choose r k‖ * ‖(m : ℚ_[p])‖ ^ k) := by
        rw [mul_right_comm, mul_comm]; gcongr; exact norm_pow_le h k
    _ ≤ ‖h‖ ^ k * ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ k := by gcongr

/-- The exponent law `(1 + h) ^ r * (1 + h) ^ s = (1 + h) ^ (r + s)` for absolutely convergent
binomial series, from the Chu–Vandermonde identity. -/
private lemma binomialSum_mul [CompleteSpace A] {h : A} {r s : ℚ_[p]}
    (hr : Summable fun k ↦ ‖Ring.choose r k • h ^ k‖)
    (hs : Summable fun k ↦ ‖Ring.choose s k • h ^ k‖) :
    binomialSum h r * binomialSum h s = binomialSum h (r + s) := by
  rw [binomialSum, binomialSum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hr hs,
    binomialSum]
  refine tsum_congr fun n ↦ ?_
  rw [Ring.add_choose_eq n (Commute.all r s), sum_smul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hij]

private lemma binomialSum_zero (h : A) : binomialSum h (0 : ℚ_[p]) = 1 := by
  rw [binomialSum, tsum_eq_single 0 fun k hk ↦ by
    rw [Ring.choose_zero_pos _ (Nat.pos_of_ne_zero hk), zero_smul]]
  simp

private lemma binomialSum_one (h : A) : binomialSum h (1 : ℚ_[p]) = 1 + h := by
  have hc (k : ℕ) : Ring.choose (1 : ℚ_[p]) k = (Nat.choose 1 k : ℚ_[p]) := by
    simpa using Ring.choose_natCast (R := ℚ_[p]) 1 k
  rw [binomialSum, tsum_eq_sum (s := range 2) fun k hk ↦ ?_]
  · simp [sum_range_succ, hc]
  · rw [hc, Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, zero_smul]

/-- A principal unit `1 + h` of a Banach algebra over `ℚ_[p]` with
`‖h‖ * p ^ (v_p(m) + 1 / (p - 1)) ≤ ρ < 1` has an `m`-th root `z` with `‖z - 1‖ ≤ ρ / (1 - ρ)`,
namely the binomial series `∑ₖ (1/m choose k) • h ^ k`. -/
theorem exists_pow_eq_one_add_and_norm_sub_one_le [NormOneClass A] [CompleteSpace A] {m : ℕ}
    (hm : 0 < m) {h : A} {ρ : ℝ}
    (hh : ‖h‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1)) ≤ ρ) (hρ : ρ < 1) :
    ∃ z : A, z ^ m = 1 + h ∧ ‖z - 1‖ ≤ ρ / (1 - ρ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm0 : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm.ne'
  have hρ0 : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ ‖h‖ * _).trans hh
  have hρ' : ‖h‖ * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) / ‖(m : ℚ_[p])‖ ≤ ρ := by
    rwa [Padic.norm_eq_zpow_neg_valuation hm0, Padic.valuation_natCast, zpow_neg, zpow_natCast,
      div_inv_eq_mul, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hp0,
      add_comm (1 / ((p : ℝ) - 1))]
  -- The `k`-th term of `binomialSum h (j / m)` has norm at most `ρ ^ k`.
  have hle (j k : ℕ) : ‖Ring.choose ((j : ℚ_[p]) / (m : ℚ_[p])) k • h ^ k‖ ≤ ρ ^ k :=
    (norm_choose_smul_pow_le hm (by rw [mul_div_cancel₀ _ hm0]; exact
      IsUltrametricDist.norm_natCast_le_one _ _) h k).trans (by gcongr)
  have hS (j : ℕ) : Summable fun k ↦ ‖Ring.choose ((j : ℚ_[p]) / (m : ℚ_[p])) k • h ^ k‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle j) (summable_geometric_of_lt_one hρ0 hρ)
  have key (j : ℕ) : binomialSum h (((1 : ℕ) : ℚ_[p]) / (m : ℚ_[p])) ^ j =
      binomialSum h ((j : ℚ_[p]) / (m : ℚ_[p])) := by
    induction j with
    | zero => rw [pow_zero, Nat.cast_zero, zero_div, binomialSum_zero]
    | succ j ih => rw [pow_succ, ih, binomialSum_mul (hS j) (hS 1), ← add_div, ← Nat.cast_add]
  refine ⟨_, (key m).trans (by rw [div_self hm0, binomialSum_one]), ?_⟩
  have hS1 := (summable_nat_add_iff 1).2 (hS 1)
  rw [binomialSum, (hS 1).of_norm.tsum_eq_zero_add, Ring.choose_zero_right, one_smul, pow_zero,
    add_sub_cancel_left]
  calc _ ≤ ∑' k, ‖Ring.choose (((1 : ℕ) : ℚ_[p]) / (m : ℚ_[p])) (k + 1) • h ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm hS1
    _ ≤ ∑' k : ℕ, ρ * ρ ^ k := hS1.tsum_le_tsum (fun k ↦ pow_succ' ρ k ▸ hle 1 (k + 1))
        ((summable_geometric_of_lt_one hρ0 hρ).mul_left ρ)
    _ = ρ / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ, div_eq_mul_inv]

end PrincipalUnitRoot

/-- A principal unit `1 + h` of a Banach algebra over `ℚ_[p]` with
`‖h‖ * p ^ (v_p(m) + 1 / (p - 1)) < 1` has an `m`-th root, namely the binomial series
`∑ₖ (1/m choose k) • h ^ k`. -/
theorem exists_pow_eq_one_add {p : ℕ} [Fact p.Prime] {A : Type*} [NormedCommRing A]
    [NormOneClass A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A] {m : ℕ} (hm : 0 < m) {h : A}
    (hh : ‖h‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1)) < 1) :
    ∃ z : A, z ^ m = 1 + h :=
  (exists_pow_eq_one_add_and_norm_sub_one_le hm le_rfl hh).imp fun _ ↦ And.left

end SectionConjecture.Phase2
