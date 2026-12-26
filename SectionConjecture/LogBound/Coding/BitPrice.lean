import SectionConjecture.LogBound.Coding.DigitRates
import SectionConjecture.LogBound.Coding.Denominator
import SectionConjecture.LogBound.MovingGates.QuotientPrice

/-!
# Cost of the binary powers of the encoded polynomials

Pocode 121–188 and Proof-UniversalPrices §3. Pay for the actual coefficients
of the extra arc terms and the common factorial in the correction steps.
This gives a bound on binary degree divided by ramp degree, with no
multiplicative cost for the number of correction steps.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open Real OAI.Algebra MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {n : ℕ} {g : EncodingParameters}

/-- The log price of the correction steps, using the norm budget for a
single compressed polynomial. -/
def correction (g : EncodingParameters) (n : ℕ) : ℝ :=
  log (1 + g.fee n) + log g.K + log g.R + g.R * log 2 +
    (g.R + 1) * g.R * g.K * log g.K

private theorem fee_nonneg (hg : g.Funded n) : 0 ≤ g.fee n :=
  mul_nonneg (room_nonneg n hg.mild.nonneg _) (integerEncodingNormBound_nonneg ..)

/-- The cost of repeating a compressed response, including the polynomial
used to divide by powers of the repeat index. -/
theorem correction_le_of_mild (h : Mild g.k g.a) (hr : 0 < g.R) :
    g.fee n * (g.K * integerDivisionNormBound g.R g.H) ≤ exp (correction g n) := by
  have hk := cutoff_pos h
  have hf : 0 ≤ g.fee n :=
    mul_nonneg (room_nonneg n h.nonneg _) (integerEncodingNormBound_nonneg ..)
  have hh : 0 < g.H := pow_pos (Nat.factorial_pos _) _
  have h1 : 1 ≤ (g.H : ℝ) := by exact_mod_cast hh
  have h2 : log g.H ≤ g.R * g.K * log g.K := by
    have hfac := Nat.factorial_pos g.K
    rw [show g.H = g.K.factorial ^ g.R from rfl, Nat.cast_pow, log_pow, mul_assoc,
      ← log_pow (g.K : ℝ) g.K]
    have hle : (g.K.factorial : ℝ) ≤ (g.K : ℝ) ^ g.K := by
      exact_mod_cast Nat.factorial_le_pow g.K
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) hle) (Nat.cast_nonneg _)
  have h3 : log (1 + (g.H : ℝ)) ≤ log 2 + log g.H := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (mul_nonneg (Nat.cast_nonneg _) (integerDivisionNormBound_nonneg ..))).trans ?_
  unfold integerDivisionNormBound
  rw [← log_le_iff_le_exp (by positivity)]
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [log_pow]
  unfold correction
  linarith only [h2, mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h2))
    (Nat.cast_nonneg (α := ℝ) g.R)]

/-- A funded encoder in particular satisfies the logarithmic bound. -/
theorem correction_le (hg : g.Funded n) :
    g.fee n * (g.K * integerDivisionNormBound g.R g.H) ≤ exp (correction g n) :=
  correction_le_of_mild hg.mild (hg.r_pos.trans_le hg.r_le)

/-- A strict threshold in bits for exp A. -/
def bits (A : ℝ) : ℕ := ⌊A / log 2⌋₊ + 1

/-- The chosen binary threshold strictly exceeds the charged norm. -/
theorem exp_lt_bits (A : ℝ) : exp A < (2 : ℝ) ^ bits A := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have h : A / log 2 < (bits A : ℝ) := by
    simpa only [bits, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (A / log 2)
  rw [← log_lt_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  exact (div_lt_iff₀ hp).mp h

/-- The actual binary degree per ramp unit is linear in the logarithmic
charge. -/
theorem bits_le {A : ℝ} (hA : 0 ≤ A) : (bits A : ℝ) ≤ A / log 2 + 1 := by
  rw [bits, Nat.cast_succ]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

/-- A sharper binary-degree estimate for the same encoded response,
preserving the separate costs of every other coordinate. -/
theorem encode_price (hg : g.Funded n) {t : IntegerEncodingPolynomial n}
    (hr : g.Ready 1 t) {B : ℝ} (ht : ‖t‖ ≤ exp B)
    (hb : ∀ m ∈ t.support, m .b = 0) {r : ThetaLimit n → ℕ}
    (hx : ∀ m ∈ t.support, ∀ q, q ≠ .b → m q ≤ r q * m .u) :
    ∃ u, g.Encodes (g.bill n) t u ∧ ∀ m ∈ u.support,
      (m .b : ℝ) ≤ 2 * (max B (correction g n) / log 2 + 1) * m .u ∧
      ∀ q, q ≠ .b → m q ≤ r q * m .u := by
  have hf := fee_nonneg hg
  have hC : 0 ≤ correction g n := by
    have hlog := log_nonneg (le_add_of_nonneg_right hf : (1 : ℝ) ≤ 1 + g.fee n)
    unfold correction
    positivity
  let A := max B (correction g n)
  have he := exp_lt_bits A
  obtain ⟨u, hu, hx⟩ := encode_binary hg hr
    ((correction_le hg).trans_lt ((exp_le_exp.mpr (le_max_right ..)).trans_lt he))
    (ht.trans_lt ((exp_le_exp.mpr (le_max_left ..)).trans_lt he)) hb hx
  refine ⟨u, hu, fun m hm => ⟨?_, (hx m hm).2⟩⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (hx m hm).1
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bits_le (hC.trans (le_max_right ..))) (by norm_num))
      (Nat.cast_nonneg _))

/-- The jet polynomial for the p-free multiplier costs at most R times
its log size when the numerator already includes one copy. -/
theorem encode_coeff_le {D R : ℕ} (hD : 0 < D) (hR : 0 < R) {m : ℤ} {B : ℝ}
    (hm : ‖m‖ ≤ exp (log D + B)) (i : ℕ) :
    ‖(encode m D R).coeff i‖ ≤ exp (B + R * (log 2 + log D)) := by
  have he := (encode_bounds m hD hR).2.2 i
  have he' : ‖(encode m D R).coeff i‖ ≤ ‖m‖ * (2 : ℝ) ^ R * D ^ (R - 1) := by
    simp only [Int.norm_eq_abs]
    exact_mod_cast he
  refine he'.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)).trans ?_)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow, Nat.cast_sub hR,
    Nat.cast_one]
  exact le_of_eq (by ring)

open MovingGates.Radial

/-- With the common multiplier from radial integration, the extra
denominator contribution is linear in the cutoff n. -/
theorem arc_encode_coeff_le (p : Nat.Primes) (b n : ℕ) {R : ℕ} (hR : 0 < R)
    {m : ℤ} {B : ℝ} (hm : ‖m‖ ≤ exp (log (multiplier p n ^ b : ℕ) + B)) (i : ℕ) :
    ‖(encode m (multiplier p n ^ b) R).coeff i‖ ≤
      exp (B + R * (log 2 + b * (7 * (n : ℝ)))) :=
  (encode_coeff_le (pow_pos (multiplier_pos p n) b) hR hm i).trans
    (exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (log_multiplier p n b)) (Nat.cast_nonneg _))))

end
end SectionConjecture.LogBound.Coding
