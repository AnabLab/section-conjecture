import Mathlib.Analysis.Complex.Order
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Logarithmic derivatives of complex power series

Formal bookkeeping for the L-series of a class character of a function field over a finite field
(H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section 5.1). A power series with
constant term one is determined by its logarithmic derivative `T f' / f`. The product of `f (ζ T)`
over the `n`-th roots of unity `ζ` only sees the coefficients of the logarithmic derivative
whose index is divisible by `n`.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open PowerSeries Finset

/-- The relation `T f' = l f`, so `l` is the logarithmic derivative of `f` with respect to
`T d/dT`. -/
def IsLogDeriv (f l : ℂ⟦X⟧) : Prop :=
  ∀ m : ℕ, (m : ℂ) * coeff m f = coeff m (l * f)

/-- The logarithmic derivative as an identity of power series. -/
theorem isLogDeriv_iff {f l : ℂ⟦X⟧} : IsLogDeriv f l ↔ X * derivative f = l * f := by
  rw [PowerSeries.ext_iff]
  refine forall_congr' fun m => ?_
  suffices h : coeff m (X * derivative f) = (m : ℂ) * coeff m f by rw [h]
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- Logarithmic derivatives add under products. -/
theorem IsLogDeriv.prod {ι : Type*} (s : Finset ι) {f l : ι → ℂ⟦X⟧}
    (h : ∀ i ∈ s, IsLogDeriv (f i) (l i)) : IsLogDeriv (∏ i ∈ s, f i) (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [isLogDeriv_iff]
    simp only [prod_empty, sum_empty, zero_mul]
    rw [show (1 : ℂ⟦X⟧) = C (1 : ℂ) by simp, derivative_C, mul_zero]
  | insert i s hi ih =>
    have h₁ := isLogDeriv_iff.mp (h i (mem_insert_self i s))
    have h₂ := isLogDeriv_iff.mp (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [isLogDeriv_iff, prod_insert hi, sum_insert hi, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination (∏ j ∈ s, f j) * h₁ + f i * h₂

/-- Substituting `a T` for `T` does the same to the logarithmic derivative. -/
theorem IsLogDeriv.rescale {f l : ℂ⟦X⟧} (h : IsLogDeriv f l) (a : ℂ) :
    IsLogDeriv (rescale a f) (rescale a l) := fun m => by
  rw [← map_mul, coeff_rescale, coeff_rescale, ← h m]
  ring

/-- A power series is determined by its constant term and its logarithmic derivative. -/
theorem IsLogDeriv.ext {f g l : ℂ⟦X⟧} (hf : IsLogDeriv f l) (hg : IsLogDeriv g l)
    (hl : coeff 0 l = 0) (h : coeff 0 f = coeff 0 g) : f = g := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0) ?_
    rw [hf m, hg m, coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, hl, zero_mul, zero_mul]
    · rw [ih p.2 (by omega)]

open scoped ComplexOrder in
/-- A power series with constant term one whose logarithmic derivative has nonnegative
coefficients has a nonzero coefficient wherever the logarithmic derivative has one. -/
theorem IsLogDeriv.coeff_ne_zero {f l : ℂ⟦X⟧} (hf : IsLogDeriv f l) (h1 : coeff 0 f = 1)
    (hl : ∀ m, 0 ≤ coeff m l) {m : ℕ} (hlm : coeff m l ≠ 0) : coeff m f ≠ 0 := by
  have hl0 : coeff 0 l = 0 := by
    have h := hf 0
    rw [coeff_mul, Nat.antidiagonal_zero, sum_singleton, h1] at h
    simpa using h.symm
  have hnn : ∀ m, 0 ≤ coeff m f := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [h1]; exact zero_le_one
      have hsum : 0 ≤ (m : ℂ) * coeff m f := by
        rw [hf m, coeff_mul]
        refine sum_nonneg fun p hp => ?_
        have hp' := mem_antidiagonal.mp hp
        rcases Nat.eq_zero_or_pos p.1 with h0 | h0
        · rw [h0, hl0, zero_mul]
        · exact mul_nonneg (hl _) (ih p.2 (by omega))
      have hpos : (0 : ℂ) < m := by exact_mod_cast hm
      exact le_of_mul_le_mul_left (by rwa [mul_zero]) hpos
  intro h0
  have h := hf m
  rw [h0, mul_zero, coeff_mul] at h
  have hz := (sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (hl p.1) (hnn p.2)).mp h.symm (m, 0)
    (by simp)
  rw [h1, mul_one] at hz
  exact hlm hz

/-- The sum of `f (ζ T)` over the `n`-th roots of unity `ζ` keeps the coefficients with index
divisible by `n`, multiplied by `n`. -/
theorem coeff_sum_rescale {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (f : ℂ⟦X⟧)
    (m : ℕ) : coeff m (∑ i ∈ range n, rescale (ζ ^ i) f) = if n ∣ m then n * coeff m f else 0 := by
  rw [map_sum]
  simp only [coeff_rescale, ← sum_mul]
  have hs : ∑ i ∈ range n, (ζ ^ i) ^ m = ∑ i ∈ range n, (ζ ^ m) ^ i :=
    sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hs]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · have h1 : ζ ^ m ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd m).mp h')
    have hg := mul_neg_geom_sum (ζ ^ m) n
    rw [← pow_mul, mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hg
    rw [(mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr h1.symm), zero_mul]

/-- If the coefficients of `f` vanish from some index on, so do those of a finite product of
substitutions `f (a T)`. -/
theorem exists_coeff_prod_rescale_eq_zero {ι : Type*} (s : Finset ι) (a : ι → ℂ) {f : ℂ⟦X⟧}
    {M : ℕ} (hf : ∀ m, M ≤ m → coeff m f = 0) :
    ∃ B, ∀ m, B ≤ m → coeff m (∏ i ∈ s, rescale (a i) f) = 0 := by
  have hp : ∀ i, ∃ p : Polynomial ℂ, rescale (a i) f = (p : ℂ⟦X⟧) := fun i =>
    ⟨trunc M (rescale (a i) f), by
      ext m
      rw [Polynomial.coeff_coe, coeff_trunc]
      split_ifs with h
      · rfl
      · rw [coeff_rescale, hf m (not_lt.mp h), mul_zero]⟩
  choose p hp using hp
  have he : ∏ i ∈ s, rescale (a i) f = ((∏ i ∈ s, p i : Polynomial ℂ) : ℂ⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    exact prod_congr rfl fun i _ => hp i
  refine ⟨(∏ i ∈ s, p i).natDegree + 1, fun m hm => ?_⟩
  rw [he, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

open scoped ComplexOrder in
/-- Let `f` and `g` have constant term one and logarithmic derivatives `l` and `l'` that agree at
the indices divisible by `n`. If `l'` has nonnegative coefficients and nonzero ones at
arbitrarily large multiples of `n`, then the coefficients of `f` do not vanish from some
index on. -/
theorem not_eventually_zero_of_logDeriv {f g l l' : ℂ⟦X⟧} (hf : IsLogDeriv f l)
    (hg : IsLogDeriv g l') (hf1 : coeff 0 f = 1) (hg1 : coeff 0 g = 1) {n : ℕ} (hn : 0 < n)
    (hll : ∀ m, n ∣ m → coeff m l = coeff m l') (hl' : ∀ m, 0 ≤ coeff m l')
    (hinf : ∀ B, ∃ m, B ≤ m ∧ n ∣ m ∧ coeff m l' ≠ 0) (M : ℕ) :
    ¬ ∀ m, M ≤ m → coeff m f = 0 := by
  intro h
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hF := IsLogDeriv.prod (range n) fun i _ => hf.rescale (ζ ^ i)
  have hG := IsLogDeriv.prod (range n) fun i _ => hg.rescale (ζ ^ i)
  have hL : ∑ i ∈ range n, PowerSeries.rescale (ζ ^ i) l =
      ∑ i ∈ range n, PowerSeries.rescale (ζ ^ i) l' := by
    ext m
    rw [coeff_sum_rescale hζ, coeff_sum_rescale hζ]
    split_ifs with hm
    · rw [hll m hm]
    · rfl
  have hone : ∀ {e : ℂ⟦X⟧}, coeff 0 e = 1 →
      coeff 0 (∏ i ∈ range n, PowerSeries.rescale (ζ ^ i) e) = 1 := fun {e} he => by
    rw [coeff_zero_eq_constantCoeff_apply, map_prod]
    refine prod_eq_one fun i _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, he]
  have hG0 : coeff 0 (∑ i ∈ range n, PowerSeries.rescale (ζ ^ i) l') = 0 := by
    have h0 := hG 0
    rw [coeff_mul, Nat.antidiagonal_zero, sum_singleton, hone hg1] at h0
    simpa using h0.symm
  rw [hL] at hF
  have he := hF.ext hG hG0 ((hone hf1).trans (hone hg1).symm)
  obtain ⟨B, hB⟩ := exists_coeff_prod_rescale_eq_zero (range n) (fun i => ζ ^ i) h
  obtain ⟨m, hm, hnm, hm0⟩ := hinf (B + 1)
  refine hG.coeff_ne_zero (hone hg1) (fun j => ?_) (m := m) ?_ ?_
  · rw [coeff_sum_rescale hζ]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (hl' j)
    · exact le_rfl
  · rw [coeff_sum_rescale hζ, ite_eq_left hnm]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hm0
  · rw [← he]
    exact hB m (by omega)

end SectionConjecture.Standard.HasseNorm
