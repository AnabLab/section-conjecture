import SectionConjecture.LogBound.MovingGates.DigitArc

/-!
# The common multiplier for logarithmic coefficients

Trperiod 798–805, 859–909 (Lemma `lem:divide`) and Proof-UniversalPrices
§3. Remove the p-part of the lcm before taking powers. The initial scaling
pays that part in the original radial degree. Count logarithm factors in
a product and take a common maximum over the summands.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real Finset

variable (p : Nat.Primes)

/-- One logarithm in degrees up to n costs only the prime-to-p part of
the lcm. -/
def multiplier (n : ℕ) : ℕ := ordCompl[p.val] (Nat.lcmUpto n)

/-- This multiplier also works for the zero jet. -/
theorem multiplier_pos (n : ℕ) : 0 < multiplier p n :=
  Nat.ordCompl_pos p.val (Nat.lcmUpto_ne_zero n)

/-- The same multiplier to any power is a unit at the designated prime. -/
theorem coprime_multiplier (n b : ℕ) : p.val.Coprime (multiplier p n ^ b) :=
  (Nat.coprime_ordCompl p.property (Nat.lcmUpto_ne_zero n)).pow_right b

/-- Increasing the cutoff preserves divisibility. -/
theorem multiplier_dvd {m n : ℕ} (hm : m ≤ n) : multiplier p m ∣ multiplier p n :=
  Nat.ordCompl_dvd_ordCompl_of_dvd
    (Finset.lcm_dvd fun _ hj => Finset.dvd_lcm ((Icc_subset_Icc le_rfl hm) hj)) _

/-- The Chebyshev estimate makes the log size linear in the cutoff for
a fixed number of logarithms. -/
theorem log_multiplier (n b : ℕ) : log ((multiplier p n ^ b : ℕ) : ℝ) ≤ b * (7 * (n : ℝ)) := by
  rw [Nat.cast_pow, log_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp := multiplier_pos p n
  refine (log_le_log (by positivity : 0 < (multiplier p n : ℝ))
    (Nat.cast_le.mpr (Nat.ordCompl_le (Nat.lcmUpto n) p.val))).trans ?_
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem clears_term {j m : ℕ} (hj : j ∈ Icc 1 m) (c : ℕ) :
    j ∣ multiplier p m * p.val ^ ((c + 1) * j) := by
  have h : j ∣ Nat.lcmUpto m := Finset.dvd_lcm (f := id) hj
  have hpow : j.factorization p.val ≤ (c + 1) * j :=
    (Nat.factorization_lt _ (Nat.ne_of_gt (mem_Icc.mp hj).1)).le.trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))
  rw [mul_comm]
  exact (Nat.ordProj_mul_ordCompl_eq_self j p.val).symm.dvd.trans <|
    Nat.mul_dvd_mul (pow_dvd_pow p.val hpow) (Nat.ordCompl_dvd_ordCompl_of_dvd h p.val)

/-- A single power series, priced by its number of logarithm factors. -/
def Clears (b : ℕ) (f : PowerSeries qbar) : Prop :=
  ∀ m, IsIntegral ℤ ((multiplier p m : qbar) ^ b * PowerSeries.coeff m f)

variable {p} {b b' : ℕ} {f g : PowerSeries qbar}

namespace Clears

/-- A single integer clears all coefficients of a jet at once. -/
theorem through (hf : Clears p b f) {m n : ℕ} (hm : m ≤ n) :
    IsIntegral ℤ ((multiplier p n : qbar) ^ b * PowerSeries.coeff m f) := by
  obtain ⟨z, hz⟩ := multiplier_dvd p hm
  rw [hz, Nat.cast_mul, mul_pow, mul_comm, ← mul_assoc, mul_comm (PowerSeries.coeff m f)]
  exact (hf m).mul ((isIntegral_natCast z).pow b)

/-- Increase the bound on the number of logarithm factors. -/
theorem mono (hf : Clears p b f) (h : b ≤ b') : Clears p b' f := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  intro m
  rw [add_comm, pow_add, mul_assoc]
  exact ((isIntegral_natCast _).pow _).mul (hf m)

/-- The number of logarithms adds under multiplication, regardless of the
number of terms in the Cauchy product. -/
theorem mul (hf : Clears p b f) (hg : Clears p b' g) : Clears p (b + b') (f * g) := by
  intro m
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun ij hij => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [pow_add, mul_mul_mul_comm]
  exact (hf.through (le_of_add_le_left h.le)).mul (hg.through (le_of_add_le_right h.le))

/-- A finite sum with the same bound on each summand keeps the denominator. -/
theorem sum {ι : Type} {s : Finset ι} {x : ι → PowerSeries qbar}
    (hx : ∀ i ∈ s, Clears p b (x i)) : Clears p b (∑ i ∈ s, x i) := by
  intro m
  rw [map_sum, Finset.mul_sum]
  exact IsIntegral.sum _ fun i hi => hx i hi m

/-- Integral series contribute no logarithm factors. -/
theorem of_integral (hf : ∀ m, IsIntegral ℤ (PowerSeries.coeff m f)) : Clears p 0 f :=
  fun m => by simpa using hf m

/-- The product of a list of monomials uses the sum of their bounds. -/
theorem prod {ι : Type} {s : Finset ι} {x : ι → PowerSeries qbar} {d : ι → ℕ}
    (hx : ∀ i ∈ s, Clears p (d i) (x i)) : Clears p (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty]
    refine of_integral fun m => ?_
    rw [PowerSeries.coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (hx i (mem_insert_self ..)).mul (ih fun j hj => hx j (mem_insert_of_mem hj))

end Clears

/-- The infinite arc whose jets are given by the integrated polynomials. -/
def series (p : Nat.Primes) (c : ℕ) (a : ℕ → ℕ → qbar) : PowerSeries qbar :=
  PowerSeries.mk (coeff p c a)

/-- The scaling cancels all p-factors of every denominator, uniformly
in the cutoff. -/
theorem clears_series (p : Nat.Primes) (c : ℕ) {a : ℕ → ℕ → qbar}
    (ha : ∀ m j, j ∈ Icc 1 m → IsIntegral ℤ (a m j)) :
    Clears p 1 (series p c a) := by
  intro m
  rw [pow_one, series, PowerSeries.coeff_mk, coeff, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  obtain ⟨z, hz⟩ := clears_term p hj c
  have hj' : (j : qbar) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hj).1)
  have he : (multiplier p m : qbar) * p.val ^ ((c + 1) * j) = (j : qbar) * z := by
    exact_mod_cast hz
  convert (ha m j hj).mul (isIntegral_natCast z) using 1
  rw [← mul_div_assoc, div_eq_iff hj']
  linear_combination a m j * he

variable {ι κ : Type} [Fintype ι] (u : (j : ℕ) → (Fin j → ι) → qbar)
  (d : κ → qbar) (r : ι → ℕ → κ)

/-- The infinite arc agrees through degree n with the substitution used
to build the time polynomial. -/
theorem coeff_series (p : Nat.Primes) (c : ℕ) {m n : ℕ} (hm : m ≤ n) :
    PowerSeries.coeff m (series p c (grouped u d r)) =
      PowerSeries.coeff m (integrated u d r p c n) := by
  rw [series, PowerSeries.coeff_mk, coeff_integrated u d r p c hm]

/-- The shifted numerator before division is integral in every degree. -/
theorem grouped_integral (hu : ∀ j w, IsIntegral ℤ (u j w)) (hd : ∀ x, IsIntegral ℤ (d x))
    (m j : ℕ) : IsIntegral ℤ (grouped u d r m j) := by
  rw [grouped, component, map_sum]
  refine IsIntegral.sum _ fun w _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_prod]
  refine (hu j w).mul (IsIntegral.sum _ fun l _ => IsIntegral.prod _ fun i _ => ?_)
  rw [PowerSeries.coeff_mk]
  exact hd _

/-- Applied to the digit series of trperiod 830–842, one logarithm
costs a single p-free multiplier. -/
theorem clears_integrated (p : Nat.Primes) (c : ℕ)
    (hu : ∀ j w, IsIntegral ℤ (u j w)) (hd : ∀ x, IsIntegral ℤ (d x)) :
    Clears p 1 (series p c (grouped u d r)) :=
  clears_series p c fun m j _ => grouped_integral u d r hu hd m j

/-- The group coordinates require no division. Their series use the same
parameter scaling and the same alphabet. -/
def groupSeries (p : Nat.Primes) (c : ℕ) : PowerSeries qbar :=
  PowerSeries.mk fun m => ∑ j ∈ Icc 1 m,
    grouped u d r m j * (p.val : qbar) ^ ((c + 1) * j)

/-- A group entry adds no logarithm factors to a monomial. -/
theorem clears_group (p : Nat.Primes) (c : ℕ)
    (hu : ∀ j w, IsIntegral ℤ (u j w)) (hd : ∀ x, IsIntegral ℤ (d x)) :
    Clears p 0 (groupSeries u d r p c) := by
  refine .of_integral fun m => ?_
  rw [groupSeries, PowerSeries.coeff_mk]
  exact IsIntegral.sum _ fun j _ => (grouped_integral u d r hu hd m j).mul
    ((isIntegral_natCast _).pow _)

/-- The group series is also a radial series with its homogeneous
numerator in degree j multiplied by j. Thus it uses the identical
powered substitution in `Radial.uniform`. -/
theorem groupSeries_eq (p : Nat.Primes) (c : ℕ) :
    groupSeries u d r p c = series p c (grouped (fun j w => j * u j w) d r) := by
  apply PowerSeries.ext
  intro m
  rw [groupSeries, series, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff]
  refine sum_congr rfl fun j hj => ?_
  have hj' : (j : qbar) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hj).1)
  have hg : grouped (fun j w => j * u j w) d r m j = j * grouped u d r m j := by
    simp only [grouped, component, map_sum, PowerSeries.coeff_C_mul, Finset.mul_sum, mul_assoc]
  rw [hg]
  field_simp

omit [Fintype ι] in
/-- The change to the group numerators costs at most one unit of
archimedean slope. -/
theorem group_bound {L : ℝ}
    (hu : ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ w, v.abv (u j w) ≤ exp (v.arch (L * j))) :
    ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ w,
      v.abv (j * u j w) ≤ exp (v.arch ((L + 1) * j)) := by
  intro v j hj w
  have hj' : v.abv j ≤ exp (v.arch j) := by
    have h : (j : ℝ) ≤ exp j := by linarith [Real.add_one_le_exp j]
    simpa using v.abv_intCast_le (z := j) (a := j) (by simpa using h)
  rw [add_mul, one_mul, Emb.arch_add, add_comm]
  exact v.abv_mul_le hj' (hu v j hj w)

end
end SectionConjecture.LogBound.MovingGates.Radial
