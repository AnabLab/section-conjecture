import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Trace.Basic
import SectionConjecture.PartI.DifferentTower

/-!
# Traces of powers and the formal logarithm

`eq:tracepower` (`intnorms.tex`, lines 149–158): for `w` in the maximal ideal of a finite
extension `M` of a `p`-adic field `E` and for `j ≥ 1`, `v_p(Tr_{M/E}(w^j)) ≥ v_p(j) - C`, where
`C` depends only on `p` and a bound `e` for the absolute ramification index of `E`. With the norms
of `ℂ_p` this reads `‖Tr_{M/E}(w^j)‖ ≤ p^C ‖j‖`. Here `C = e`, which bounds
`sup_{m ≥ 1} (v_p(m) - m/e)`.

In the manuscript, `P(T) = ∏_τ (1 - τ(w) T)` over the `E`-embeddings `τ` of `M` has constant
coefficient one and its other coefficients in the maximal ideal of `E`, and its negative formal
logarithm is `∑_j Tr_{M/E}(w^j) T^j / j`. We avoid logarithms of power series:

* `coeff_eq_of_mul_eq_neg_X_mul_derivative`: if `P(0) = 1`, `G(0) = 0` and `P G = -T P'`, then
  `[T^j] G = j ∑_m (-1)^m [T^j] (P - 1)^m / m`. This is `G = -T (log P)'`, proved by truncating
  the geometric series for `1 / P`.
* `norm_coeff_le_of_mul_eq_neg_X_mul_derivative`: the resulting bound over an ultrametric field.
* `norm_sum_pow_le_of_sum_pow_mem`: Newton's identities (`MvPolynomial.mul_esymm_eq_sum`) give
  `P G = -T P'` for `P = ∑_l (-1)^l e_l(x) T^l = ∏_i (1 - x_i T)` and
  `G = ∑_{j ≥ 1} (∑_i x_i^j) T^j`, and they put the coefficients of `P` in every subfield that
  contains the power sums of the `x_i`.
* `norm_algebraMap_trace_pow_le`: the estimate, with `x_τ = τ(w)` (`trace_eq_sum_embeddings`).
-/

namespace SectionConjecture.PartI

open PowerSeries

section Algebra

/-- The `n`-th coefficient of `X f'` is `n` times that of `f`. -/
private theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, mul_comm]; push_cast; rfl

variable {F : Type*} [Field F] [CharZero F]

/-- **The logarithm of a power series from its logarithmic derivative.** Let `P(0) = 1` and
`G(0) = 0` with `P G = -X P'`. Then `G = -X (log P)'`, where
`log P = ∑_{m ≥ 1} (-1)^(m - 1) (P - 1)^m / m`. On coefficients,
`[X^j] G = j ∑_{m ≤ j} (-1)^m [X^j] (P - 1)^m / m`; the term `m = 0` vanishes since `1 / 0 = 0`.

The proof truncates the geometric series for `1 / P`: with `Q = P - 1` and
`R = ∑_{i < j} (-Q)^i`, we have `R P = 1 - (-Q)^j`, so `G = -R X Q' + (-Q)^j G`, and the last
term vanishes to order `j + 1`. -/
theorem coeff_eq_of_mul_eq_neg_X_mul_derivative {P G : F⟦X⟧} (hP : constantCoeff P = 1)
    (hG : constantCoeff G = 0) (h : P * G = -(X * d⁄dX P)) (j : ℕ) :
    coeff j G = (j : F) * ∑ m ∈ Finset.range (j + 1),
      (-1 : F) ^ m / (m : F) * coeff j ((P - 1) ^ m) := by
  set Q := P - 1 with hQdef
  have hQ : constantCoeff Q = 0 := by simp [Q, hP]
  have hPQ : P = 1 - -Q := by simp [Q]
  have hdP : d⁄dX P = d⁄dX Q := by
    rw [hPQ, map_sub, derivative_one, map_neg, zero_sub, neg_neg]
  have hRP : (∑ i ∈ Finset.range j, (-Q) ^ i) * P = 1 - (-Q) ^ j := by
    rw [hPQ]
    exact geom_sum_mul_neg (-Q) j
  have hG' : G = -((∑ i ∈ Finset.range j, (-Q) ^ i) * (X * d⁄dX Q)) + (-Q) ^ j * G := by
    calc G = ((∑ i ∈ Finset.range j, (-Q) ^ i) * P + (-Q) ^ j) * G := by rw [hRP]; ring
    _ = (∑ i ∈ Finset.range j, (-Q) ^ i) * (P * G) + (-Q) ^ j * G := by ring
    _ = _ := by rw [h, hdP]; ring
  have hdvd : X ^ (j + 1) ∣ (-Q) ^ j * G := by
    rw [pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hQ])) j) (X_dvd_iff.mpr hG)
  have h0 : coeff j ((-Q) ^ j * G) = 0 := X_pow_dvd_iff.mp hdvd j (Nat.lt_succ_self j)
  have hterm (i : ℕ) : coeff j ((-Q) ^ i * (X * d⁄dX Q)) * ((i + 1 : ℕ) : F) =
      (-1) ^ i * (j * coeff j (Q ^ (i + 1))) := by
    have hd : X * d⁄dX (Q ^ (i + 1)) = C ((i + 1 : ℕ) : F) * (Q ^ i * (X * d⁄dX Q)) := by
      rw [derivative_pow, map_natCast, Nat.add_sub_cancel]
      ring
    have hc := congrArg (coeff j) hd
    rw [coeff_X_mul_derivative, coeff_C_mul] at hc
    have hneg : (-Q) ^ i * (X * d⁄dX Q) = C ((-1 : F) ^ i) * (Q ^ i * (X * d⁄dX Q)) := by
      rw [neg_pow, map_pow, map_neg, map_one]
      ring
    rw [hneg, coeff_C_mul, hc]
    ring
  rw [hG', map_add, h0, add_zero, map_neg, Finset.sum_mul, map_sum, Finset.sum_range_succ',
    Nat.cast_zero, div_zero, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have ht := hterm i
  rw [← eq_div_iff hi] at ht
  rw [ht, pow_succ]
  ring

end Algebra

section Ultrametric

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- If every coefficient of `Q` has norm at most `ρ`, then every coefficient of `Q^m` has norm at
most `ρ^m`, by the ultrametric inequality. -/
private theorem norm_coeff_pow_le {Q : F⟦X⟧} {ρ : ℝ} (hρ : 0 ≤ ρ) (hQ : ∀ n, ‖coeff n Q‖ ≤ ρ)
    (m n : ℕ) : ‖coeff n (Q ^ m)‖ ≤ ρ ^ m := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, coeff_mul, pow_succ]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (ih _) (hQ _) (norm_nonneg _) (pow_nonneg hρ _)

/-- **Logarithmic derivatives over an ultrametric field.** Let `P(0) = 1` and `G(0) = 0` with
`P G = -X P'`. If the coefficients of `P - 1` have norm at most `ρ` and `ρ^m ≤ K ‖m‖` for every
`m ≥ 1`, then `‖[X^j] G‖ ≤ K ‖j‖`. Indeed `[X^j] G / j`, the coefficient of `-log P`, is a sum of
terms `± [X^j] (P - 1)^m / m` (`coeff_eq_of_mul_eq_neg_X_mul_derivative`), each of norm at most
`ρ^m / ‖m‖ ≤ K` (`norm_coeff_pow_le`). -/
theorem norm_coeff_le_of_mul_eq_neg_X_mul_derivative [CharZero F] {P G : F⟦X⟧}
    (hP : constantCoeff P = 1) (hG : constantCoeff G = 0) (h : P * G = -(X * d⁄dX P))
    {ρ K : ℝ} (hρ : 0 ≤ ρ) (hPρ : ∀ n, ‖coeff n (P - 1)‖ ≤ ρ)
    (hK : ∀ m : ℕ, 0 < m → ρ ^ m ≤ K * ‖(m : F)‖) (j : ℕ) :
    ‖coeff j G‖ ≤ K * ‖(j : F)‖ := by
  have hK0 : 0 ≤ K := by
    have h1 := hK 1 one_pos
    rw [pow_one, Nat.cast_one, norm_one, mul_one] at h1
    exact hρ.trans h1
  rw [coeff_eq_of_mul_eq_neg_X_mul_derivative hP hG h, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hK0 fun m _ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hK0
  · have hm0 : 0 < ‖(m : F)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm.ne')
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div_mul_eq_div,
      div_le_iff₀ hm0]
    exact (norm_coeff_pow_le hρ hPρ m j).trans (hK m hm)

end Ultrametric

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `v e ≤ e² + 2^v` for natural numbers `v` and `e`: by `2 v e ≤ v² + e²` and `v² ≤ 2^(v + 1)`. -/
private theorem mul_le_mul_self_add_two_pow (v e : ℕ) : v * e ≤ e * e + 2 ^ v := by
  have h : ∀ n : ℕ, n * n ≤ 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := Nat.lt_two_pow_self (n := n)
      rw [pow_succ]
      nlinarith
  have := h v
  nlinarith [sq_nonneg ((v : ℤ) - e)]

/-- `p^(-m/e) ≤ p^e ‖m‖_p` for `m ≥ 1`, that is, `v_p(m) - m/e ≤ e`. This holds because
`m ≥ p^(v_p(m)) ≥ 2^(v_p(m))`. -/
theorem rpow_neg_inv_pow_le_mul_norm_natCast {e : ℕ} (he : 0 < e) {m : ℕ} (hm : 0 < m) :
    ((p : ℝ) ^ (-(e : ℝ)⁻¹)) ^ m ≤ (p : ℝ) ^ (e : ℝ) * ‖(m : ℚ_[p])‖ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnorm : ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p m : ℝ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hm.ne'), Padic.valuation_natCast,
      ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  have hpv : p ^ padicValNat p m ≤ m := Nat.le_of_dvd hm pow_padicValNat_dvd
  have h2p : 2 ^ padicValNat p m ≤ p ^ padicValNat p m :=
    Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _
  have key : padicValNat p m * e ≤ e * e + m :=
    (mul_le_mul_self_add_two_pow _ e).trans (by omega)
  have key' : (padicValNat p m : ℝ) * e ≤ e * e + m := by exact_mod_cast key
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hdiv : (padicValNat p m : ℝ) - e ≤ m / e := by
    rw [le_div_iff₀ he']
    linarith
  calc -(e : ℝ)⁻¹ * m = -(m / e) := by ring
    _ ≤ -((padicValNat p m : ℝ) - e) := by linarith
    _ = e + -(padicValNat p m : ℝ) := by ring

/-- **Power sums with symmetric functions in a discretely valued subfield.** Let `S ⊆ ℂ_p` be a
subfield whose elements of norm less than one have norm at most `p^(-1/e)`, and let `x_i ∈ ℂ_p`
be finitely many elements of norm at most `r < 1` whose power sums all lie in `S`. Then
`‖∑_i x_i^j‖ ≤ p^e ‖j‖` for every `j ≥ 1`.

By Newton's identities (`MvPolynomial.mul_esymm_eq_sum`) the elementary symmetric functions
`e_l(x)` lie in `S`. For `l ≥ 1` they have norm at most `r^l < 1`, hence at most `p^(-1/e)`. The
same identities say that `P = ∑_l (-1)^l e_l(x) X^l` and `G = ∑_{j ≥ 1} (∑_i x_i^j) X^j` satisfy
`P G = -X P'`, so `norm_coeff_le_of_mul_eq_neg_X_mul_derivative` applies, with
`K = p^e` by `rpow_neg_inv_pow_le_mul_norm_natCast`. -/
theorem norm_sum_pow_le_of_sum_pow_mem {ι : Type*} [Fintype ι] {e : ℕ} (he : 0 < e)
    (S : Subfield ℂ_[p]) (hS : ∀ y ∈ S, ‖y‖ < 1 → ‖y‖ ^ e ≤ ‖(p : ℚ_[p])‖)
    (x : ι → ℂ_[p]) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hx : ∀ i, ‖x i‖ ≤ r)
    (hsum : ∀ k, ∑ i, x i ^ k ∈ S) {j : ℕ} (hj : 0 < j) :
    ‖∑ i, x i ^ j‖ ≤ (p : ℝ) ^ (e : ℝ) * ‖(j : ℚ_[p])‖ := by
  classical
  set a : ℕ → ℂ_[p] := fun l ↦ MvPolynomial.eval x (MvPolynomial.esymm ι ℂ_[p] l) with ha
  have hps (k : ℕ) : MvPolynomial.eval x (MvPolynomial.psum ι ℂ_[p] k) = ∑ i, x i ^ k := by
    simp [MvPolynomial.psum]
  have ha_eq (l : ℕ) : a l = ∑ t ∈ Finset.powersetCard l Finset.univ, ∏ i ∈ t, x i := by
    simp [a, MvPolynomial.esymm]
  have newton (k : ℕ) : (k : ℂ_[p]) * a k = (-1) ^ (k + 1) *
      ∑ b ∈ Finset.antidiagonal k with b.1 < k, (-1) ^ b.1 * a b.1 * ∑ i, x i ^ b.2 := by
    have h := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum ι ℂ_[p] k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, hps] at h
    exact h
  have hmem (l : ℕ) : a l ∈ S := by
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [a, MvPolynomial.esymm_zero, map_one]
        exact S.one_mem
      · have hl' : (l : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
        have hal : a l = (l : ℂ_[p])⁻¹ * ((l : ℂ_[p]) * a l) := by
          rw [inv_mul_cancel_left₀ hl']
        rw [hal, newton l]
        refine S.mul_mem (S.inv_mem (natCast_mem S l))
          (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (S.sum_mem fun b hb ↦ ?_))
        exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
          (ih _ (Finset.mem_filter.mp hb).2)) (hsum _)
  have hsmall (l : ℕ) : ‖a l‖ ≤ r ^ l := by
    rw [ha_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0 _) fun t ht ↦ ?_
    rw [norm_prod, ← (Finset.mem_powersetCard.mp ht).2, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hx i
  set ρ : ℝ := (p : ℝ) ^ (-(e : ℝ)⁻¹) with hρ
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hp0 _
  have haρ (l : ℕ) (hl : 0 < l) : ‖a l‖ ≤ ρ := by
    have h1 : ‖a l‖ < 1 := (hsmall l).trans_lt (pow_lt_one₀ hr0 hr hl.ne')
    have h2 := hS _ (hmem l) h1
    rw [Padic.norm_p] at h2
    calc ‖a l‖ = (‖a l‖ ^ e) ^ (e⁻¹ : ℝ) :=
          (Real.pow_rpow_inv_natCast (norm_nonneg _) he.ne').symm
      _ ≤ ((p : ℝ)⁻¹) ^ (e⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = ρ := by rw [Real.inv_rpow hp0, hρ, Real.rpow_neg hp0]
  have hnat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  set P : ℂ_[p]⟦X⟧ := PowerSeries.mk fun l ↦ (-1) ^ l * a l with hP
  set G : ℂ_[p]⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else ∑ i, x i ^ k with hG
  have hP0 : constantCoeff P = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp [a, MvPolynomial.esymm_zero]
  have hG0 : constantCoeff G = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ite_eq_left rfl]
  have hPG : P * G = -(X * d⁄dX P) := by
    ext k
    rw [coeff_mul, map_neg, coeff_X_mul_derivative]
    simp only [P, G, coeff_mk]
    have hfilter : ∑ b ∈ Finset.antidiagonal k,
        (-1) ^ b.1 * a b.1 * (if b.2 = 0 then 0 else ∑ i, x i ^ b.2) =
        ∑ b ∈ Finset.antidiagonal k with b.1 < k, (-1) ^ b.1 * a b.1 * ∑ i, x i ^ b.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := Finset.mem_antidiagonal.mp hb
      by_cases h : b.2 = 0
      · have : ¬ b.1 < k := by omega
        simp [h, this]
      · have : b.1 < k := by omega
        simp [h, this]
    rw [hfilter]
    calc _ = (-1) ^ (k + 1) * ((-1) ^ (k + 1) *
          ∑ b ∈ Finset.antidiagonal k with b.1 < k, (-1) ^ b.1 * a b.1 * ∑ i, x i ^ b.2) := by
          rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k + 1, rfl⟩, one_mul]
      _ = (-1) ^ (k + 1) * ((k : ℂ_[p]) * a k) := by rw [newton k]
      _ = _ := by ring
  have hcoeff (n : ℕ) : ‖coeff n (P - 1)‖ ≤ ρ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [map_sub, coeff_zero_eq_constantCoeff_apply, hP0, coeff_zero_one, sub_self, norm_zero]
      exact hρ0
    · rw [map_sub, coeff_one, ite_eq_right hn.ne', sub_zero, coeff_mk, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul]
      exact haρ n hn
  have hK (m : ℕ) (hm : 0 < m) : ρ ^ m ≤ (p : ℝ) ^ (e : ℝ) * ‖(m : ℂ_[p])‖ := by
    rw [hnat]
    exact rpow_neg_inv_pow_le_mul_norm_natCast p he hm
  have hbound := norm_coeff_le_of_mul_eq_neg_X_mul_derivative hP0 hG0 hPG hρ0 hcoeff hK j
  rwa [coeff_mk, ite_eq_right hj.ne', hnat] at hbound

/-- **Traces of powers** (`eq:tracepower`, `intnorms.tex`, lines 149–158), with the constant
`C = e`. Let `E/ℚ_p` be finite, embedded in `ℂ_p`, such that every element of the maximal ideal
of `E` has valuation at least `1/e`. Let `M ⊆ ℂ_p` be a finite extension of `E` and `w ∈ M` with
`‖w‖ < 1`. Then `‖Tr_{M/E}(w^j)‖ ≤ p^e ‖j‖` for every `j ≥ 1`.

The trace is the power sum of the `τ(w)` over the `E`-embeddings `τ : M → ℂ_p`
(`trace_eq_sum_embeddings`). These have the norm of `w` (`CpExt.norm_algHom_eq`), and all their
power sums are traces, hence lie in `E`; `norm_sum_pow_le_of_sum_pow_mem` applies. -/
theorem norm_algebraMap_trace_pow_le {e : ℕ} (he : 0 < e) {E : Type} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]]
    [IsScalarTower ℚ_[p] E ℂ_[p]]
    (hE : ∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖)
    (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (w : M)
    (hw : ‖(w : ℂ_[p])‖ < 1) {j : ℕ} (hj : 0 < j) :
    ‖algebraMap E ℂ_[p] (Algebra.trace E M (w ^ j))‖ ≤ (p : ℝ) ^ (e : ℝ) * ‖(j : ℚ_[p])‖ := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have : FiniteDimensional ℚ_[p] M := FiniteDimensional.trans ℚ_[p] E M
  have htr (k : ℕ) : algebraMap E ℂ_[p] (Algebra.trace E M (w ^ k)) =
      ∑ σ : M →ₐ[E] ℂ_[p], σ w ^ k := by
    rw [trace_eq_sum_embeddings ℂ_[p]]
    simp only [map_pow]
  have hnorm (σ : M →ₐ[E] ℂ_[p]) : ‖σ w‖ ≤ ‖(w : ℂ_[p])‖ :=
    (CpExt.norm_algHom_eq (σ.restrictScalars ℚ_[p]) (M.val.restrictScalars ℚ_[p]) w).le
  rw [htr]
  refine norm_sum_pow_le_of_sum_pow_mem p he (algebraMap E ℂ_[p]).fieldRange ?_
    (fun σ : M →ₐ[E] ℂ_[p] ↦ σ w) (norm_nonneg _) hw hnorm (fun k ↦ ?_) hj
  · intro y hy hy1
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp hy
    exact hE x hy1
  · rw [← htr]
    exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩

end Padic

end SectionConjecture.PartI
