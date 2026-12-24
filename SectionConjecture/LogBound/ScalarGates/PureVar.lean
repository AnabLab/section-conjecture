import SectionConjecture.LogBound.ScalarGates.Stored
import SectionConjecture.LogBound.ScalarGates.PureLog

/-!
# Pure logarithmic steps between a constant centre and an endpoint variable

manuscript/pojunction.tex l.159–164 and trchoice.tex l.82–88, [S] l.9930–9947 and
l.10056–10069: the coordinates are moved one at a time by `F_tr` from the identity, where
every root is a constant, to their values, which may be an endpoint variable `u₀`, `u` or `t`.
`PureLog.lean` prices the steps between two algebraic centres. Here one end is the constant
centre `c^N` (for instance `c = 1`) and the other the endpoint variable `X_a`, with marked
root `X_a^{k/e_a}` (`n k = e_a` for the ramp roots).

* `pureInGate`: the Taylor gate of `F_tr` from `c^N` to `X_a`: `F_tr` expanded at
  `X_a (1+y)` (`trFrameAt`, by `slide`) after `F_tr⁻¹` expanded at `c^N (1+x)`
  (`constFrameInvAt`, constant coefficients). `pureOutGate` is the step back, and
  `pureVarUnit` the pair as a unit.
* `quote_pureInGate`, `quote_pureOutGate`: the step into the variable has no pole. The step
  back has a pole of order `N k + 2 D e_a` in `a` alone: `N k` from the Laurent root
  `X_a^{-k/e_a}` of `F_tr⁻¹`, and `D e_a` each from the powers of `c^N/X_a` and
  `c^N/X_a − 1`. The inverse of the root is not assumed to be Aground anywhere.
* The slopes are raised only at infinity, in `a`: the slope in `a` is zero at every finite
  place, in particular at the chosen odd prime. The constant `c` (for instance `1/D_k`)
  enters only the offset `pureVarCost`, through `(2D+1) N |log‖σ c‖|`, never a slope.
* `stored_pureVarGate`: the step and the step back are stored over every number field
  containing `ζ_N` and `c`, with the budget `pureVarBudget`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_infinity rate_wild
  rate_abs_log)
open Equiv (Perm)

variable {L : Type} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-! ### The gates -/

section Gates

variable {K : Type} [Field K] [CharZero K]

variable (L) in
/-- `F_tr` expanded at the constant centre `c^N (1+y)`, with constant coefficients. -/
def constFrameAt (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (c : Kˣ) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (pureFrameAt ζ T c).map (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K))

variable (L) in
/-- `F_tr⁻¹` expanded at the constant centre `c^N (1+x)`. -/
def constFrameInvAt (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (c : Kˣ) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (pureFrameInvAt ζ T c).map (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K))

/-- `F_tr` expanded at the endpoint variable `X_a (1+y)`. -/
def trFrameAt (e : L → ℕ+) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (transFrame ζ T a k).map (slide (e a : ℕ) a)

/-- `F_tr⁻¹` expanded at the endpoint variable `X_a (1+x)`. -/
def trFrameInvAt (e : L → ℕ+) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    Matrix Λ Λ (PowerSeries (Puiseux L K)) :=
  (transFrameInv ζ T a k).map (slide (e a : ℕ) a)

variable (L N) in
/-- The constant centre `c^N`, as a unit. -/
def constCentre (c : Kˣ) : (Puiseux L K)ˣ where
  val := HahnSeries.C ((c : K) ^ N)
  inv := HahnSeries.C (((c : K) ^ N)⁻¹)
  val_inv := by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ c.ne_zero), map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ c.ne_zero), map_one]

/-- The endpoint variable `X_a`, as a unit. -/
def varCentre (e : L → ℕ+) (a : L) : (Puiseux L K)ˣ :=
  monomial (Pi.single a (e a : ℤ))

/-- **The pure step from the constant centre `c^N` to the endpoint variable `X_a`**, with `D`
modes. -/
def pureInGate (e : L → ℕ+) (D : ℕ) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (c : Kˣ) (a : L)
    (k : ℤ) : Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K) :=
  centreGate D (trFrameAt e ζ T a k) (constFrameInvAt L ζ T c) (constCentre L N c)
    (varCentre e a)

/-- **The pure step back from `X_a` to `c^N`.** -/
def pureOutGate (e : L → ℕ+) (D : ℕ) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (c : Kˣ) (a : L)
    (k : ℤ) : Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K) :=
  centreGate D (constFrameAt L ζ T c) (trFrameInvAt e ζ T a k) (varCentre e a)
    (constCentre L N c)

variable (e : L → ℕ+) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
include hζ hT

omit [Fintype L] [DecidableEq L] in
theorem constFrameAt_mul_inv (c : Kˣ) : constFrameAt L ζ T c * constFrameInvAt L ζ T c = 1 := by
  have h : pureFrameAt ζ T c * pureFrameInvAt ζ T c = 1 :=
    charMatrix_mul_inv hζ hT (fun _ => rootSeries N c)
  rw [constFrameAt, constFrameInvAt, ← Matrix.map_mul, h,
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [Fintype L] [DecidableEq L] in
theorem constFrameInvAt_mul (c : Kˣ) : constFrameInvAt L ζ T c * constFrameAt L ζ T c = 1 := by
  have h : pureFrameInvAt ζ T c * pureFrameAt ζ T c = 1 :=
    charMatrix_inv_mul hζ hT (fun _ => rootSeries N c)
  rw [constFrameAt, constFrameInvAt, ← Matrix.map_mul, h,
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [Fintype L] in
theorem trFrameAt_mul_inv (a : L) (k : ℤ) :
    trFrameAt e ζ T a k * trFrameInvAt e ζ T a k = 1 := by
  change (slide (e a : ℕ) a).mapMatrix _ * (slide (e a : ℕ) a).mapMatrix _ = 1
  rw [← map_mul, transFrame_mul_inv hζ hT, map_one]

omit [Fintype L] in
theorem trFrameInvAt_mul (a : L) (k : ℤ) :
    trFrameInvAt e ζ T a k * trFrameAt e ζ T a k = 1 := by
  change (slide (e a : ℕ) a).mapMatrix _ * (slide (e a : ℕ) a).mapMatrix _ = 1
  rw [← map_mul, transFrameInv_mul hζ hT, map_one]

/-- The step to `X_a` and the step back, as a unit. -/
def pureVarUnit (c : Kˣ) (a : L) (k : ℤ) : (Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K))ˣ where
  val := pureInGate e D ζ T c a k
  inv := pureOutGate e D ζ T c a k
  val_inv := centreGate_inv D (trFrameAt_mul_inv e hζ hT a k) (constFrameInvAt_mul hζ hT c) _ _
  inv_val := centreGate_inv D (constFrameAt_mul_inv hζ hT c) (trFrameInvAt_mul e hζ hT a k) _ _

end Gates

/-! ### Cost -/

section Cost

variable {K : Type} [Field K] [CharZero K] {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}

/-- The offset of the step and of the step back, for `x = log‖σ c‖`: two character matrices,
the binomial coefficients of both expansions, `(2D+1) N |x|` from the constant centre, and at
infinity the Laurent root and `O(D)`. -/
def pureVarCost (v : Option Nat.Primes) (N D ea : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  2 * transCost v N + 2 * D * (wild v N + wild v ea) + (2 * D + 1) * N * |x| +
    infinity v * (1 + |(N * k : ℝ)| / ea + D * log 2 + 7 * D)

theorem pureVarCost_nonneg (v : Option Nat.Primes) (N D ea : ℕ) (k : ℤ) (x : ℝ) :
    0 ≤ pureVarCost v N D ea k x := by
  unfold pureVarCost
  have := transCost_nonneg v N
  have := wild_nonneg v N
  have := wild_nonneg v ea
  have := infinity_nonneg v
  have := log_nonneg one_le_two
  positivity

omit [CharZero K] [NeZero N] in
theorem norm_pow_le_units (c : Kˣ) : ‖σ ((c : K) ^ N)‖ ≤ exp (N * |log ‖σ (c : K)‖|) := by
  have hc := norm_pos_units (σ := σ) c
  have e1 : ‖σ (c : K)‖ ^ N = exp (N * log ‖σ (c : K)‖) := by
    rw [← log_pow, exp_log (pow_pos hc N)]
  rw [map_pow, norm_pow, e1]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))

omit [CharZero K] [NeZero N] in
theorem norm_inv_pow_le_units (c : Kˣ) :
    ‖σ (((c : K) ^ N)⁻¹)‖ ≤ exp (N * |log ‖σ (c : K)‖|) := by
  have hc := norm_pos_units (σ := σ) c
  have e1 : ‖σ (c : K)‖ ^ N = exp (N * log ‖σ (c : K)‖) := by
    rw [← log_pow, exp_log (pow_pos hc N)]
  rw [map_inv₀, map_pow, norm_inv, norm_pow, e1, ← exp_neg]
  refine exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (neg_abs_le (log ‖σ (c : K)‖)) (Nat.cast_nonneg N :
    (0 : ℝ) ≤ N)
  linarith

omit [CharZero K] [NeZero N] [Fintype L] in
theorem val_varCentre_mul_inv (e : L → ℕ+) (a : L) (c : Kˣ) :
    ((varCentre e a * (constCentre L N c)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) =
      HahnSeries.C (((c : K) ^ N)⁻¹) *
        ((monomial (Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [Units.val_mul, mul_comm]
  rfl

omit [CharZero K] [NeZero N] [Fintype L] in
theorem val_constCentre_mul_inv (e : L → ℕ+) (a : L) (c : Kˣ) :
    ((constCentre L N c * (varCentre e a)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) =
      HahnSeries.C ((c : K) ^ N) *
        ((monomial (-Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) : Puiseux L K) := by
  rw [Units.val_mul, varCentre, monomial_inv]
  rfl

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N) (T : (Unit → ZMod N) → Perm Λ) (D : ℕ)
include hζ

/-- **The cost of the step into the variable** at the place `v`: no pole, the slope raised by
the archimedean unit in `a` only, and the offset `pureVarCost`. -/
theorem quote_pureInGate (c : Kˣ) (a : L) {k : ℤ} (hk : 0 ≤ k) {h' : L → ℝ} (hh' : 0 ≤ h')
    (ha : infinity v ≤ h' a) :
    Quote e v σ h' 0 (pureVarCost v N D (e a) k (log ‖σ (c : K)‖)) (pureInGate e D ζ T c a k) := by
  set x := log ‖σ (c : K)‖
  have hx : 0 ≤ (N : ℝ) * |x| := by positivity
  have HΦ : ∀ j < D, Quote e v σ h' 0 (transCost v N + 2 * wild v (e a) * D)
      ((trFrameAt e ζ T a k).map (PowerSeries.coeff j)) := fun j hj => by
    have := (quote_transFrame (e := e) (σ := σ) (h := 0) hζ T a hk le_rfl).slide a j rfl hh'
      (by rw [Pi.zero_apply, zero_add]; exact ha)
    refine this.mono_b ?_
    rw [Pi.zero_apply, Int.cast_zero, abs_zero, mul_zero, zero_div, add_zero]
    have : (j : ℝ) ≤ D := by exact_mod_cast hj.le
    have := wild_nonneg v (e a)
    nlinarith
  have HΨ : ∀ j < D, Quote e v σ h' 0 ((N * |x| + infinity v + 2 * D * wild v N) + transCost v N)
      ((constFrameInvAt L ζ T c).map (PowerSeries.coeff j)) := fun j hj =>
    quote_coeff_charMatrix hζ T fun n hn => norm_coeff_rootSeries_inv_pow c hn hj.le
  have Hs : Bill e v σ h' 0 (N * |x|) (HahnSeries.C (((c : K) ^ N)⁻¹) *
      ((monomial (Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) : Puiseux L K)) := by
    have := (bill_C (e := e) (h := h') (norm_inv_pow_le_units (N := N) c)).mul
      (bill_monomial (e := e) (σ := σ) (i := Pi.single a (e a : ℤ)) (m := 0)
        (by rw [add_zero]; exact Pi.single_nonneg.2 (by positivity)) hh')
    rw [zero_add, add_zero] at this
    exact this
  have Hγ : Bill e v σ h' 0 (N * |x| + infinity v * log 2) (HahnSeries.C (((c : K) ^ N)⁻¹) *
      ((monomial (Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) : Puiseux L K) - 1) := by
    rw [sub_eq_add_neg]
    refine Hs.add bill_one.neg (fun hv => ?_) (fun hv => ?_)
    · subst v
      rw [infinity_none, one_mul, exp_add, exp_log two_pos, exp_zero, mul_two]
      linarith [one_le_exp hx]
    · simp [infinity, hv, hx]
  have hD : ∀ {b : ℝ} {g : Puiseux L K}, 0 ≤ b → Bill e v σ h' 0 b g →
      ∀ j < D, Bill e v σ h' 0 (D * b) (g ^ j) := by
    intro b g hb H j hj
    have := H.pow j
    rw [smul_zero] at this
    exact this.mono_b (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hb)
  have H := quote_taylorGate HΦ HΨ
    (hD (add_nonneg hx (mul_nonneg (infinity_nonneg v) (log_nonneg one_le_two))) Hγ) (hD hx Hs)
  simp only [add_zero] at H
  rw [pureInGate, centreGate, val_varCentre_mul_inv]
  refine H.mono_b ?_
  have hk' : 0 ≤ infinity v * (|(N * k : ℝ)| / ((e a : ℕ) : ℝ)) :=
    mul_nonneg (infinity_nonneg v) (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  calc _ = pureVarCost v N D (e a) k x - infinity v * (|(N * k : ℝ)| / ((e a : ℕ) : ℝ)) := by
        unfold pureVarCost
        ring
    _ ≤ _ := by linarith

/-- **The cost of the step back** at the place `v`: a pole of order `N k + 2 D e_a` in `a`
alone, the slope raised by the archimedean unit in `a` only, and the offset `pureVarCost`. -/
theorem quote_pureOutGate (c : Kˣ) (a : L) {k : ℤ} (hk : 0 ≤ k) {h' : L → ℝ} (hh' : 0 ≤ h')
    (ha : infinity v ≤ h' a) :
    Quote e v σ h' (Pi.single a (N * k + 2 * (D * (e a : ℤ))))
      (pureVarCost v N D (e a) k (log ‖σ (c : K)‖)) (pureOutGate e D ζ T c a k) := by
  set x := log ‖σ (c : K)‖
  have hx : 0 ≤ (N : ℝ) * |x| := by positivity
  have hpole : (0 : L → ℤ) ≤ Pi.single a (e a : ℤ) := Pi.single_nonneg.2 (by positivity)
  have HΦ : ∀ j < D, Quote e v σ h' 0 ((N * |x| + infinity v + 2 * D * wild v N) + transCost v N)
      ((constFrameAt L ζ T c).map (PowerSeries.coeff j)) := fun j hj =>
    quote_coeff_charMatrix hζ T fun n hn => norm_coeff_rootSeries_pow c hn hj.le
  have HΨ : ∀ j < D, Quote e v σ h' (Pi.single a (N * k))
      (transCost v N + infinity v * |(N * k : ℝ)| / ((e a : ℕ) : ℝ) + 2 * wild v (e a) * D)
      ((trFrameInvAt e ζ T a k).map (PowerSeries.coeff j)) := fun j hj => by
    have := (quote_transFrameInv (e := e) (σ := σ) (h := 0) hζ T a hk le_rfl).slide a j rfl hh'
      (by rw [Pi.zero_apply, zero_add]; exact ha)
    refine this.mono_b ?_
    rw [Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
    have : (j : ℝ) ≤ D := by exact_mod_cast hj.le
    have := wild_nonneg v (e a)
    nlinarith
  have Hs : Bill e v σ h' (Pi.single a (e a : ℤ)) (N * |x|) (HahnSeries.C ((c : K) ^ N) *
      ((monomial (-Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) : Puiseux L K)) := by
    have := (bill_C (e := e) (h := h') (norm_pow_le_units (N := N) (σ := σ) c)).mul
      (bill_monomial (e := e) (σ := σ) (i := -Pi.single a (e a : ℤ))
        (m := Pi.single a (e a : ℤ)) (by rw [neg_add_cancel]) hh')
    rw [zero_add, add_zero] at this
    exact this
  have Hγ : Bill e v σ h' (Pi.single a (e a : ℤ)) (N * |x| + infinity v * log 2)
      (HahnSeries.C ((c : K) ^ N) *
        ((monomial (-Pi.single a (e a : ℤ)) : (Puiseux L K)ˣ) : Puiseux L K) - 1) := by
    rw [sub_eq_add_neg]
    refine Hs.add (bill_one.mono le_rfl hh' hpole le_rfl).neg (fun hv => ?_) (fun hv => ?_)
    · subst v
      rw [infinity_none, one_mul, exp_add, exp_log two_pos, exp_zero, mul_two]
      linarith [one_le_exp hx]
    · simp [infinity, hv, hx]
  have hD : ∀ {b : ℝ} {g : Puiseux L K}, 0 ≤ b → Bill e v σ h' (Pi.single a (e a : ℤ)) b g →
      ∀ j < D, Bill e v σ h' (Pi.single a (D * (e a : ℤ))) (D * b) (g ^ j) := by
    intro b g hb H j hj
    refine (H.pow j).mono le_rfl hh' (fun i => ?_)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hb)
    rw [Pi.smul_apply]
    by_cases hi : i = a
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, nsmul_eq_mul]
      have : (j : ℤ) ≤ D := by exact_mod_cast hj.le
      have : (0 : ℤ) < (e i : ℤ) := by exact_mod_cast (e i).pos
      nlinarith
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, smul_zero]
  have H := quote_taylorGate HΦ HΨ
    (hD (add_nonneg hx (mul_nonneg (infinity_nonneg v) (log_nonneg one_le_two))) Hγ) (hD hx Hs)
  have hm : (0 : L → ℤ) + (Pi.single a (D * (e a : ℤ)) + Pi.single a (D * (e a : ℤ))) +
      Pi.single a (N * k) = Pi.single a (N * k + 2 * (D * (e a : ℤ))) := by
    rw [zero_add, ← Pi.single_add, ← Pi.single_add]
    congr 1
    ring
  rw [hm] at H
  rw [pureOutGate, centreGate, val_constCentre_mul_inv]
  refine H.mono_b (le_of_eq ?_)
  unfold pureVarCost
  ring

end Cost

/-! ### Change of field -/

section Map

variable {K K' : Type} [Field K] [Field K'] [CharZero K] [CharZero K'] (φ : K →+* K')

omit [Fintype L] [DecidableEq L] in
theorem constFrameAt_map (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (c : Kˣ) :
    (constFrameAt L ζ T c).map (PowerSeries.map (up φ)) =
      constFrameAt L (φ ζ) T (Units.map (φ : K →* K') c) := by
  have h1 : (pureFrameAt ζ T c).map (PowerSeries.map φ) =
      pureFrameAt (φ ζ) T (Units.map (φ : K →* K') c) := by
    rw [pureFrameAt, pureFrameAt, charMatrix_map_powerSeries, map_rootSeries]
  rw [constFrameAt, constFrameAt, ← h1, Matrix.map_map, Matrix.map_map]
  congr 1
  funext x
  refine PowerSeries.ext fun n => ?_
  simp only [Function.comp_apply, PowerSeries.coeff_map]
  exact up_C φ _

omit [Fintype L] [DecidableEq L] in
theorem constFrameInvAt_map (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (c : Kˣ) :
    (constFrameInvAt L ζ T c).map (PowerSeries.map (up φ)) =
      constFrameInvAt L (φ ζ) T (Units.map (φ : K →* K') c) := by
  have h1 : (pureFrameInvAt ζ T c).map (PowerSeries.map φ) =
      pureFrameInvAt (φ ζ) T (Units.map (φ : K →* K') c) := by
    rw [pureFrameInvAt, pureFrameInvAt, charMatrix_map_powerSeries, map_rootSeries_inv]
  rw [constFrameInvAt, constFrameInvAt, ← h1, Matrix.map_map, Matrix.map_map]
  congr 1
  funext x
  refine PowerSeries.ext fun n => ?_
  simp only [Function.comp_apply, PowerSeries.coeff_map]
  exact up_C φ _

theorem trFrameAt_map (e : L → ℕ+) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    (trFrameAt e ζ T a k).map (PowerSeries.map (up φ)) = trFrameAt e (φ ζ) T a k := by
  rw [trFrameAt, trFrameAt, Matrix.map_map, ← up_transFrame φ, Matrix.map_map]
  congr 1
  funext x
  exact map_up_slide φ _ _ x

theorem trFrameInvAt_map (e : L → ℕ+) (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L)
    (k : ℤ) : (trFrameInvAt e ζ T a k).map (PowerSeries.map (up φ)) = trFrameInvAt e (φ ζ) T a k := by
  rw [trFrameInvAt, trFrameInvAt, Matrix.map_map, ← up_transFrameInv φ, Matrix.map_map]
  congr 1
  funext x
  exact map_up_slide φ _ _ x

theorem upU_pureVarUnit (e : L → ℕ+) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (c : Kˣ) (a : L)
    (k : ℤ) :
    upU φ (pureVarUnit e D hζ hT c a k) =
      pureVarUnit e D (hζ.map_of_injective φ.injective) hT (Units.map (φ : K →* K') c) a k := by
  refine Units.ext ?_
  rw [upU_val]
  change (pureInGate e D ζ T c a k).map (up φ) = pureInGate e D (φ ζ) T _ a k
  rw [pureInGate, pureInGate, centreGate, centreGate, taylorGate_map, trFrameAt_map,
    constFrameInvAt_map, val_varCentre_mul_inv, val_varCentre_mul_inv, map_sub, map_one,
    map_mul, up_C, up_monomial]
  simp only [map_inv₀, map_pow, Units.coe_map, MonoidHom.coe_coe]

end Map

/-! ### Stored -/

section Stored

/-- The offsets of the step are summable over the places: `c` enters through its height. -/
theorem rate_pureVarCost (K : Type) [Field K] [NumberField K] (N D ea : ℕ) (k : ℤ) (c : Kˣ) :
    Rate K (fun v σ => pureVarCost v N D ea k (log ‖σ (c : K)‖))
      ((2 + 2 * D) * (1 + log N) + 2 * D * (1 + log ea) +
        (2 * D + 1) * N * (2 * height (c : K)) +
        (2 * log N + 1 + |(N * k : ℝ)| / ea + D * log 2 + 7 * D) * 1) := by
  have hC : 0 ≤ 2 * log N + 1 + |(N * k : ℝ)| / ea + D * log 2 + 7 * D := by
    have := log_natCast_nonneg N
    have := log_nonneg one_le_two
    have : 0 ≤ |(N * k : ℝ)| / ea := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    positivity
  refine Rate.weaken (((((rate_wild K N).scale (by positivity : (0 : ℝ) ≤ 2 + 2 * D)).add
    ((rate_wild K ea).scale (by positivity : (0 : ℝ) ≤ 2 * D))).add
    ((rate_abs_log (c : K)).scale (by positivity : (0 : ℝ) ≤ (2 * D + 1) * N))).add
    ((rate_infinity K).scale hC))
    (fun v σ => pureVarCost_nonneg ..) (fun v σ => ?_)
  have hp : projCost v N Unit ≤ wild v N := by
    unfold projCost
    split
    · exact wild_nonneg v N
    · simp
  unfold pureVarCost transCost
  nlinarith [infinity_nonneg v]

/-- The budget of the step and of the step back: the pole `N k + 2 D e_a` in `a`, the
archimedean slope in `a` alone, and the offset `pureVarCost`. -/
def pureVarBudget (K : Type) [Field K] [NumberField K] (e : L → ℕ+) (N D : ℕ) (c : Kˣ) (a : L)
    (k : ℤ) (hk : 0 ≤ k) : GrowthBudget K e where
  m := Pi.single a (N * k + 2 * (D * (e a : ℤ)))
  b v σ := pureVarCost v N D (e a) k (log ‖σ (c : K)‖)
  h v _ := infinity v • Pi.single a 1
  m_nonneg := Pi.single_nonneg.2 (by positivity)
  b_nonneg v σ := pureVarCost_nonneg ..
  h_nonneg v _ := smul_nonneg (infinity_nonneg v) (Pi.single_nonneg.2 zero_le_one)
  b_summable := (rate_pureVarCost K N D (e a) k c).summable
  h_summable j := by
    have hj : (0 : ℝ) ≤ (Pi.single a (1 : ℝ) : L → ℝ) j := by
      by_cases h : j = a <;> simp [h]
    refine ((rate_infinity K).scale hj).summable.congr fun v => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

variable {K : Type} [Field K] [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N) {T : (Unit → ZMod N) → Perm Λ}
  (hT : ∀ d d', T (d + d') = T d * T d')

/-- **The pure step between a constant centre and an endpoint variable is stored over `K`.**
For a number field `K` containing `ζ_N` and the constant root `c`, the step to `X_a` over
`qbar` of the data carried along `φ`, and the step back, are stored over `K` with the budget
`pureVarBudget`. -/
theorem stored_pureVarGate (c : Kˣ) (a : L) {k : ℤ} (hk : 0 ≤ k) :
    FullRows.Stored φ (pureVarBudget K e N D c a k hk)
      (pureVarUnit e D (hζ.map_of_injective φ.injective) hT (Units.map (φ : K →* qbar) c) a k) := by
  rw [← upU_pureVarUnit φ e D hζ hT c a k]
  have hh (v : Option Nat.Primes) : (0 : L → ℝ) ≤ infinity v • Pi.single a 1 :=
    smul_nonneg (infinity_nonneg v) (Pi.single_nonneg.2 zero_le_one)
  have ha (v : Option Nat.Primes) : infinity v ≤ (infinity v • Pi.single a (1 : ℝ)) a := by
    simp
  refine FullRows.Stored.of_carries ⟨?_, ?_⟩
  · have Q : ∀ v (σ : K →+* completedAt v), Quote e v σ (infinity v • Pi.single a 1)
        (Pi.single a (N * k + 2 * (D * (e a : ℤ))))
        (pureVarCost v N D (e a) k (log ‖σ (c : K)‖)) (pureInGate e D ζ T c a k) :=
      fun v σ => (quote_pureInGate hζ T D c a hk (hh v) (ha v)).mono le_rfl (hh v)
        (Pi.single_nonneg.2 (by positivity)) le_rfl
    exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun v σ => (Q v σ).bulk⟩
  · have Q : ∀ v (σ : K →+* completedAt v), Quote e v σ (infinity v • Pi.single a 1)
        (Pi.single a (N * k + 2 * (D * (e a : ℤ))))
        (pureVarCost v N D (e a) k (log ‖σ (c : K)‖)) (pureOutGate e D ζ T c a k) :=
      fun v σ => quote_pureOutGate hζ T D c a hk (hh v) (ha v)
    exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun v σ => (Q v σ).bulk⟩

end Stored

end

end SectionConjecture.LogBound.ScalarGates
