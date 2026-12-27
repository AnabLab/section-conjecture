import SectionConjecture.LogBound.MovingGates.ArcDenominators
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Division by the full constant jet at the selected place

Trperiod 886–913, Lemma `lem:divide`. In the open unit disk a bounded
power series vanishing to order R at θ can be divided by `(X - θ)^R`
without increasing the bound on the coefficients. Work with finite partial
sums of Taylor coefficients. The boundary term in the division identity
for order zero gives integrality of each quotient coefficient. At higher
orders the boundary term then tends to zero.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Jet

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Filter Finset PowerSeries
open scoped Topology

variable (θ : qbar) (f g : PowerSeries qbar)

/-- The order j Taylor coefficient of the monomial of degree i at θ. -/
def term (i j : ℕ) : qbar := (i.choose j : qbar) * θ ^ (i - j)

/-- Taylor coefficient of the polynomial of terms below N. -/
def partialSum (j N : ℕ) : qbar :=
  ∑ i ∈ range N, term θ i j * PowerSeries.coeff i f

/-- Vanishing of the whole jet through order R-1 at one embedding. -/
def Vanishes (v : Emb qbar) (R : ℕ) : Prop :=
  ∀ j < R, Tendsto (fun N => v.abv (partialSum θ f j N)) atTop (𝓝 0)

private theorem sum_succ (j N : ℕ) :
    partialSum θ f j (N + 1) =
      partialSum θ f j N + term θ N j * PowerSeries.coeff N f :=
  sum_range_succ ..

private theorem term_succ (i j : ℕ) :
    term θ (i + 1) (j + 1) = term θ i j + θ * term θ i (j + 1) := by
  unfold term
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : j + 1 ≤ i
  · rw [show i - j = (i - (j + 1)) + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]
    simp

/-- The last quotient coefficient is the full boundary error in the
constant Taylor coefficient of the product. -/
theorem partial_zero (N : ℕ) :
    partialSum θ ((X - C θ) * g) 0 (N + 1) =
      -(θ ^ (N + 1) * PowerSeries.coeff N g) := by
  induction N with
  | zero =>
    simp [partialSum, term, sub_mul, coeff_zero_eq_constantCoeff_apply]
  | succ N ih =>
    rw [sum_succ, ih, term, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero, sub_mul, map_sub, coeff_succ_X_mul,
      coeff_C_mul, pow_succ θ (N + 1)]
    ring

/-- Division shifts the positive Taylor coefficients down by one,
with an explicit last term. -/
theorem partial_succ (j N : ℕ) :
    partialSum θ g j N = partialSum θ ((X - C θ) * g) (j + 1) (N + 1) +
      θ * term θ N (j + 1) * PowerSeries.coeff N g := by
  induction N with
  | zero =>
    simp [partialSum, term]
  | succ N ih =>
    rw [sum_succ, ih,
      sum_succ θ ((X - C θ) * g) _ (N + 1),
      sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, term_succ]
    ring

variable {θ f g} {v : Emb qbar} {R : ℕ}

/-- The tail bound applied to the constant jet, before division by θ. -/
private theorem small_partial (hv : v.base ≠ none) (ht : v.abv θ < 1)
    (hf : ∀ i, v.abv (PowerSeries.coeff i f) ≤ 1) (hz : Vanishes θ f v (R + 1))
    (n : ℕ) : v.abv (partialSum θ f 0 n) ≤ v.abv θ ^ n := by
  have hstep : ∀ N ≥ n, v.abv (partialSum θ f 0 n - partialSum θ f 0 N) ≤ v.abv θ ^ n := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [pow_nonneg (v.abv.nonneg θ)]
    | succ N hN ih =>
      rw [sum_succ θ f 0 N, ← sub_sub, sub_eq_add_neg]
      refine (v.isNonarchimedean hv ..).trans (max_le ih ?_)
      rw [v.abv.map_neg, map_mul, term, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero, map_pow]
      exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg θ) _) (hf N)).trans
        (pow_le_pow_of_le_one (v.abv.nonneg _) ht.le hN)
  have hlim := (hz 0 (Nat.succ_pos _)).max (tendsto_const_nhds (x := v.abv θ ^ n))
  rw [max_eq_right (pow_nonneg (v.abv.nonneg _) _)] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with N hN
  have he : partialSum θ f 0 n =
      partialSum θ f 0 N + (partialSum θ f 0 n - partialSum θ f 0 N) := by ring
  exact (le_of_eq (congrArg v.abv he)).trans
    ((v.isNonarchimedean hv ..).trans (max_le_max le_rfl (hstep N hN)))

/-- The order zero Taylor coefficient controls every quotient coefficient. -/
theorem bounded_div (hv : v.base ≠ none) (h0 : θ ≠ 0) (ht : v.abv θ < 1)
    (hf : ∀ i, v.abv (PowerSeries.coeff i ((X - C θ) * g)) ≤ 1)
    (hz : Vanishes θ ((X - C θ) * g) v (R + 1)) (n : ℕ) :
    v.abv (PowerSeries.coeff n g) ≤ 1 := by
  have h := small_partial hv ht hf hz (n + 1)
  rw [partial_zero, v.abv.map_neg, map_mul, map_pow] at h
  exact le_of_mul_le_mul_left (h.trans (mul_one _).symm.le) (pow_pos (v.abv.pos h0) _)

/-- The remaining Taylor coefficients of the quotient vanish because its
now bounded coefficients are multiplied by decaying powers of θ. -/
theorem vanishes_div (hv : v.base ≠ none) (ht : v.abv θ < 1)
    (hg : ∀ i, v.abv (PowerSeries.coeff i g) ≤ 1)
    (hz : Vanishes θ ((X - C θ) * g) v (R + 1)) : Vanishes θ g v R := by
  intro j hj
  have h1 := (hz (j + 1) (Nat.succ_lt_succ hj)).comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) ht).comp
    (tendsto_sub_atTop_nat (j + 1))
  have hlim := h1.max h2
  rw [max_self] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => v.abv.nonneg _) fun N => ?_
  rw [partial_succ]
  refine (v.isNonarchimedean hv ..).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_mul, term, map_mul, map_pow]
  have hnat : v.abv (N.choose (j + 1) : qbar) ≤ 1 :=
    (v.isNonarchimedean hv).apply_natCast_le_one (by simp) (by simp)
  exact (mul_le_of_le_one_right (by positivity) (hg N)).trans
    ((mul_le_of_le_one_left (by positivity) ht.le).trans
      (mul_le_of_le_one_left (by positivity) hnat))

/-- Integral division by all R factors at θ. -/
theorem bounded_div_pow (hv : v.base ≠ none) (h0 : θ ≠ 0) (ht : v.abv θ < 1)
    (hf : ∀ i, v.abv (PowerSeries.coeff i ((X - C θ) ^ R * g)) ≤ 1)
    (hz : Vanishes θ ((X - C θ) ^ R * g) v R) :
    ∀ i, v.abv (PowerSeries.coeff i g) ≤ 1 := by
  induction R with
  | zero => simpa using hf
  | succ R ih =>
    rw [pow_succ', mul_assoc] at hf hz
    have h := bounded_div hv h0 ht hf hz
    exact ih h (vanishes_div hv ht h hz)

/-- Where the constant term is a unit or larger, use the coefficient
recursion with one multiplier throughout the jet. -/
theorem bounded_unit (hv : v.base ≠ none) (ht : 1 ≤ v.abv θ) {M : qbar} {n : ℕ}
    (hf : ∀ i ≤ n, v.abv (M * PowerSeries.coeff i ((X - C θ) * g)) ≤ 1) :
    ∀ i ≤ n, v.abv (M * PowerSeries.coeff i g) ≤ 1 := by
  intro i hi
  induction i with
  | zero =>
    have h := hf 0 hi
    rw [sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, zero_sub, mul_neg, v.abv.map_neg,
      mul_left_comm, map_mul] at h
    exact (le_mul_of_one_le_left (v.abv.nonneg _) ht).trans h
  | succ i ih =>
    have he : θ * (M * PowerSeries.coeff (i + 1) g) =
        M * PowerSeries.coeff i g + -(M * PowerSeries.coeff (i + 1) ((X - C θ) * g)) := by
      rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul]
      ring
    refine (le_mul_of_one_le_left (v.abv.nonneg _) ht).trans ?_
    rw [← map_mul, he]
    refine (v.isNonarchimedean hv ..).trans (max_le (ih (by omega)) ?_)
    rw [v.abv.map_neg]
    exact hf _ hi

/-- Division through a fixed jet at a place with unit constant. -/
theorem bounded_unit_pow (hv : v.base ≠ none) (ht : 1 ≤ v.abv θ) {M : qbar} {n : ℕ}
    (hf : ∀ i ≤ n, v.abv (M * PowerSeries.coeff i ((X - C θ) ^ R * g)) ≤ 1) :
    ∀ i ≤ n, v.abv (M * PowerSeries.coeff i g) ≤ 1 := by
  induction R with
  | zero => simpa using hf
  | succ R ih =>
    rw [pow_succ', mul_assoc] at hf
    exact ih (bounded_unit hv ht hf)

variable {p : Nat.Primes} {b : ℕ}

/-- The chosen multiplier is a unit at all embeddings over p. -/
theorem multiplier_unit (hv : v.base = some p) (n : ℕ) :
    v.abv (multiplier p n) = 1 := by
  have hc := coprime_multiplier p n 1
  rw [pow_one] at hc
  rw [abv_nat hv (multiplier_pos p n), Nat.factorization_eq_zero_of_not_dvd
    (p.property.coprime_iff_not_dvd.mp hc), pow_zero, inv_one]

/-- Lemma `lem:divide`. At any finite place where θ is small require the
full vanishing jet, and that the place lies over p. All other finite
places use the original denominator through the desired degree. -/
theorem clears_div (h0 : θ ≠ 0) (hf : Clears p b ((X - C θ) ^ R * g))
    (hz : ∀ v : Emb qbar, v.base ≠ none → v.abv θ < 1 →
      v.base = some p ∧ Vanishes θ ((X - C θ) ^ R * g) v R) :
    Clears p b g := by
  intro n
  refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
  rcases lt_or_ge (v.abv θ) 1 with ht | ht
  · obtain ⟨hp, hj⟩ := hz v hv ht
    rw [map_mul, map_pow, multiplier_unit hp, one_pow, one_mul]
    refine bounded_div_pow hv h0 ht (fun i => ?_) hj n
    have h := (Emb.isIntegral_iff _).mp (hf i) v hv
    rwa [map_mul, map_pow, multiplier_unit hp, one_pow, one_mul] at h
  · exact bounded_unit_pow hv ht (fun i hi =>
      (Emb.isIntegral_iff _).mp (hf.through hi) v hv) n le_rfl

/-- Construct the formal quotient used for the extra series of trperiod
872–880. No denominator beyond the p-free logarithmic multiplier is needed. -/
theorem exists_quotient (h0 : θ ≠ 0) (hf : Clears p b f)
    (hz : ∀ v : Emb qbar, v.base ≠ none → v.abv θ < 1 →
      v.base = some p ∧ Vanishes θ f v R) :
    ∃ g : PowerSeries qbar, f = (X - C θ) ^ R * g ∧ Clears p b g := by
  have hu : IsUnit (X - C θ : PowerSeries qbar) := by
    rw [isUnit_iff_constantCoeff]
    simp [h0]
  obtain ⟨g, rfl⟩ := ((hu.pow R).dvd : (X - C θ) ^ R ∣ f)
  exact ⟨g, rfl, clears_div h0 hf hz⟩

end
end SectionConjecture.LogBound.MovingGates.Radial.Jet
