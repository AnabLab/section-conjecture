import SectionConjecture.LogBound.ScalarGates.Stored
import SectionConjecture.LogBound.ScalarGates.PureLog
import SectionConjecture.LogBound.ScalarGates.ArcForm
import SectionConjecture.LogBound.ArcGates.Final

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
* `pureInGate_eq_arc`, `pureOutGate_eq_arc`: both are the arc gates of `ArcGates` with an
  empty set of marked monomials, at the constant root `c` and the ramp root `X_a^{k/e_a}`,
  so the evaluation theorems for arc gates at raw unit roots apply to them.
* `stored_pureArcGate`: a pure step between two series units (for instance from `1` to
  `1 + θ − t`), whose roots and inverse roots have no negative exponents, is the arc gate with
  no marked monomials, stored by `ArcGates.stored_arcGate`.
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


/-! ### The arc form -/

section Arc

open ArcGates

variable {K : Type} [Field K] [CharZero K] {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A]
  {ζ : K} (hζ : IsPrimitiveRoot ζ N) {P : (A × ZMod N → ZMod N) → Perm Λ}
  (hP : ∀ d d', P (d + d') = P d * P d') (T : (Unit → ZMod N) → Perm Λ)

variable (L) in
/-- The constant root `c` as a unit of `Puiseux L K`. -/
def constUnit (c : Kˣ) : (Puiseux L K)ˣ :=
  Units.map (HahnSeries.C : K →+* Puiseux L K).toMonoidHom c

omit [Fintype L] [DecidableEq L] [NeZero N] [CharZero K] in
theorem constCentre_eq_pow (c : Kˣ) : constCentre L N c = constUnit L c ^ N := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  show HahnSeries.C ((c : K) ^ N) = (HahnSeries.C (c : K)) ^ N
  rw [map_pow]

omit [NeZero N] [CharZero K] in
theorem varCentre_eq_pow (e : L → ℕ+) {a : L} {k : ℤ} (hk : (N : ℤ) * k = e a) :
    (varCentre e a : (Puiseux L K)ˣ) = rampRoot a k ^ N :=
  centre_eq_pow (L := L) (K := K) (N := N) (A := PEmpty) e (q := ⟨a, fun b => b.elim, k⟩) hk

omit [Fintype L] [DecidableEq L] [CharZero K] in
/-- A character matrix of a list of constant series, coefficient by coefficient. -/
theorem charMatrix_map_C {J m : Type} [Fintype J] [DecidableEq J] [Fintype m] [DecidableEq m]
    (P' : (J → ZMod N) → Perm m) (v : J → PowerSeries K) :
    (charMatrix ζ P' v).map (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)) =
      charMatrix ζ P' (fun j => PowerSeries.map (HahnSeries.C : K →+* Puiseux L K) (v j)) := by
  rw [charMatrix, charMatrix]
  ext x y
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_prod, map_pow, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.map_C, HahnSeries.algebraMap_apply]

include hζ hP in
omit [Fintype L] [DecidableEq L] in
theorem monomialFrame_of_isEmpty {L' : Type} [Fintype L'] (f : A → Puiseux L' K) :
    monomialFrame ζ P f = 1 := by
  have h : (fun s : A × ZMod N => (sheetRoot N ζ f s : Puiseux L' K)) = 1 :=
    funext fun s => isEmptyElim s.1
  rw [monomialFrame, h, charMatrix_one hζ hP]

include hζ hP in
omit [Fintype L] [DecidableEq L] in
theorem monomialFrameInv_of_isEmpty {L' : Type} [Fintype L'] (f : A → Puiseux L' K) :
    monomialFrameInv ζ P f = 1 := by
  rw [monomialFrameInv]
  have h : ∀ M : Matrix Λ Λ (Puiseux L' K), M = charMatrix ζ P (1 : A × ZMod N → Puiseux L' K) →
      M = 1 := fun M hM => hM.trans (charMatrix_one hζ hP)
  refine h _ ?_
  congr 1
  funext s
  exact isEmptyElim s.1

omit [DecidableEq L] in
/-- The expanded moving root at the constant root `c` is `c (1+y)^{1/N}`. -/
theorem yExpand_zAt_constUnit (c : Kˣ) :
    yExpand ((zAt N (constUnit L c) : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) =
      PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
        ((rootSeries N c : (PowerSeries K)ˣ) : PowerSeries K) := by
  have hc : PowerSeries.constantCoeff (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
      ((rootSeries N c : (PowerSeries K)ˣ) : PowerSeries K)) = HahnSeries.C (c : K) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change HahnSeries.C (PowerSeries.constantCoeff
      (PowerSeries.C (c : K) * PowerSeries.binomialSeries K (1 / N : ℚ))) = _
    rw [map_mul, PowerSeries.constantCoeff_C, PowerSeries.binomialSeries_constantCoeff, mul_one]
  apply eq_of_pow_of_isUnit (F := K) (N := N)
  · rw [constantCoeff_yExpand, ySlice_zero_zAt, hc]
    rfl
  · rw [constantCoeff_yExpand, ySlice_zero_zAt]
    exact Units.isUnit _
  · have hr : ((N : ℕ) : ℚ) / (N : ℚ) = ((1 : ℕ) : ℚ) := by
      rw [Nat.cast_one]
      exact div_self (by exact_mod_cast NeZero.ne N)
    rw [← yExpand_pow (yNonneg_zAt N _), zAt_pow,
      yExpand_mul (yNonneg_lift _)
        (yNonneg_one.add (fun i hi => (le_of_lt (based_yVar i hi)) none)), yExpand_lift,
      map_add, yExpand_one, yExpand_yVar, ← map_pow, ← Units.val_pow_eq_pow_val (rootSeries N c) N,
      val_rootSeries_pow, hr, PowerSeries.binomialSeries_nat, pow_one]
    simp only [map_mul, PowerSeries.map_C, map_add, map_one, PowerSeries.map_X, map_pow]
    rfl

omit [DecidableEq L] [NeZero N] in
theorem yNonneg_zAt_constUnit_inv (c : Kˣ) :
    YNonneg (↑(zAt N (constUnit L c))⁻¹ : Puiseux (Option L) K) := by
  rw [zAt_inv_val]
  exact (yNonneg_lift _).mul
    (yNonneg_of_mem (by simpa using yRoot_zpow_mem (L := L) (K := K) N (-1)))

omit [DecidableEq L] in
theorem yExpand_zAt_constUnit_inv (c : Kˣ) :
    yExpand (↑(zAt N (constUnit L c))⁻¹ : Puiseux (Option L) K) =
      PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
        (((rootSeries N c)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) := by
  have h1 := yNonneg_zAt (L := L) (K := K) N (constUnit L c)
  have h2 := yNonneg_zAt_constUnit_inv (L := L) (N := N) c
  have e1 : PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
      (((rootSeries N c)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
      PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
        ((rootSeries N c : (PowerSeries K)ˣ) : PowerSeries K) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have e2 : yExpand ((zAt N (constUnit L c) : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) *
      yExpand (↑(zAt N (constUnit L c))⁻¹ : Puiseux (Option L) K) = 1 := by
    rw [← yExpand_mul h1 h2, Units.mul_inv, yExpand_one]
  calc yExpand (↑(zAt N (constUnit L c))⁻¹ : Puiseux (Option L) K)
      = (PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
          (((rootSeries N c)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
        PowerSeries.map (HahnSeries.C : K →+* Puiseux L K)
          ((rootSeries N c : (PowerSeries K)ˣ) : PowerSeries K)) *
        yExpand (↑(zAt N (constUnit L c))⁻¹ : Puiseux (Option L) K) := by rw [e1, one_mul]
    _ = _ := by rw [mul_assoc, ← yExpand_zAt_constUnit c, e2, mul_one]

omit [DecidableEq L] [Fintype A] [DecidableEq A] in
/-- **The arc roots at a constant centre converge** at every tuple `z`: the `y`-slices of
`c (1+y)^{1/N}` and of its inverse are constants of `K`, and with no marked monomials there
are no sheets. -/
theorem arcRootsConverge_constUnit {W : Type} [NormedField W] (σ : K →+* W) (z : L → W)
    (ζ : K) (c : Kˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    ArcRootsConverge σ z N ζ (constUnit L c) mon deg where
  root := ⟨yNonneg_zAt N _, fun k => by
    rw [← coeff_yExpand, yExpand_zAt_constUnit, PowerSeries.coeff_map]
    exact absolute_C _⟩
  root_inv := ⟨yNonneg_zAt_constUnit_inv c, fun k => by
    rw [← coeff_yExpand, yExpand_zAt_constUnit_inv, PowerSeries.coeff_map]
    exact absolute_C _⟩
  sheet s := isEmptyElim s.1
  sheet_inv s := isEmptyElim s.1
  marked a := isEmptyElim a

include hζ hP in
omit [DecidableEq L] in
/-- With no marked monomials, the expanded arc frame at the constant root `c` is `F_tr`
expanded at `c^N (1+y)`. -/
theorem constFrameAt_eq_arcPhi (c : Kˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    constFrameAt L ζ T c = arcPhi ζ P T (constUnit L c) mon deg := by
  have hZ : ∀ _ : Unit, YNonneg ((zAt N (constUnit L c) : (Puiseux (Option L) K)ˣ) :
      Puiseux (Option L) K) := fun _ => yNonneg_zAt N _
  rw [arcPhi, arcFrame, monomialFrame_of_isEmpty hζ hP, one_mul, map_yExpand_charMatrix ζ T hZ,
    constFrameAt, pureFrameAt, charMatrix_map_C, yExpand_zAt_constUnit]

include hζ hP in
omit [DecidableEq L] in
theorem constFrameInvAt_eq_arcPsi (c : Kˣ) (mon : A → Puiseux L K) (deg : A → ℕ) :
    constFrameInvAt L ζ T c = arcPsi ζ P T (constUnit L c) mon deg := by
  have hZ : ∀ _ : Unit, YNonneg (↑(zAt N (constUnit L c))⁻¹ : Puiseux (Option L) K) :=
    fun _ => yNonneg_zAt_constUnit_inv c
  rw [arcPsi, arcFrameInv, monomialFrameInv_of_isEmpty hζ hP, mul_one,
    map_yExpand_charMatrix ζ T hZ, constFrameInvAt, pureFrameInvAt, charMatrix_map_C,
    yExpand_zAt_constUnit_inv]

include hζ hP in
/-- With no marked monomials, the expanded arc frame at the ramp root `X_a^{k/e_a}` is `F_tr`
expanded at `X_a (1+y)`. -/
theorem trFrameAt_eq_arcPhi (e : L → ℕ+) {a : L} {k : ℤ} (hk : (N : ℤ) * k = e a)
    (mon : A → Puiseux L K) (deg : A → ℕ) :
    trFrameAt e ζ T a k = arcPhi ζ P T (rampRoot a k) mon deg := by
  have hq : RampSplit e N (⟨a, fun b => isEmptyElim b, k⟩ : Endpoint L K A) mon deg :=
    ⟨funext fun b => isEmptyElim b, hk, fun b => isEmptyElim b⟩
  rw [← frameAt_eq_arcPhi e ζ P T (fun b => isEmptyElim b) (fun b => isEmptyElim b) hq, frameAt,
    rampFrame, monomialFrame_of_isEmpty hζ hP, one_mul]
  rfl

include hζ hP in
theorem trFrameInvAt_eq_arcPsi (e : L → ℕ+) {a : L} {k : ℤ} (hk : (N : ℤ) * k = e a)
    (mon : A → Puiseux L K) (deg : A → ℕ) :
    trFrameInvAt e ζ T a k = arcPsi ζ P T (rampRoot a k) mon deg := by
  have hq : RampSplit e N (⟨a, fun b => isEmptyElim b, k⟩ : Endpoint L K A) mon deg :=
    ⟨funext fun b => isEmptyElim b, hk, fun b => isEmptyElim b⟩
  rw [← frameInvAt_eq_arcPsi e ζ P T (fun b => isEmptyElim b) (fun b => isEmptyElim b) hq,
    frameInvAt, rampFrameInv, monomialFrameInv_of_isEmpty hζ hP, mul_one]
  rfl

include hζ hP in
/-- **The pure step into the variable is an arc gate** with no marked monomials, from the
constant root `c` to the ramp root `X_a^{k/e_a}`. -/
theorem pureInGate_eq_arc (e : L → ℕ+) (D : ℕ) (c : Kˣ) {a : L} {k : ℤ}
    (hk : (N : ℤ) * k = e a) (mon : A → Puiseux L K) (deg : A → ℕ) :
    pureInGate e D ζ T c a k =
      centreGate D (arcPhi ζ P T (rampRoot a k) mon deg) (arcPsi ζ P T (constUnit L c) mon deg)
        (constUnit L c ^ N) (rampRoot a k ^ N) := by
  rw [pureInGate, trFrameAt_eq_arcPhi hζ hP T e hk mon deg,
    constFrameInvAt_eq_arcPsi hζ hP T c mon deg, constCentre_eq_pow, varCentre_eq_pow e hk]

include hζ hP in
/-- **The pure step back is an arc gate** with no marked monomials, from the ramp root to the
constant root. -/
theorem pureOutGate_eq_arc (e : L → ℕ+) (D : ℕ) (c : Kˣ) {a : L} {k : ℤ}
    (hk : (N : ℤ) * k = e a) (mon : A → Puiseux L K) (deg : A → ℕ) :
    pureOutGate e D ζ T c a k =
      centreGate D (arcPhi ζ P T (constUnit L c) mon deg) (arcPsi ζ P T (rampRoot a k) mon deg)
        (rampRoot a k ^ N) (constUnit L c ^ N) := by
  rw [pureOutGate, constFrameAt_eq_arcPhi hζ hP T c mon deg,
    trFrameInvAt_eq_arcPsi hζ hP T e hk mon deg, constCentre_eq_pow, varCentre_eq_pow e hk]

end Arc


/-! ### Pure steps between series units -/

section Units

open ArcGates

variable {K : Type} [Field K] [NumberField K] (φ : K →+* qbar) {e : L → ℕ+}
  (s : GrowthBudget K e) (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P : (PEmpty × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')

omit [DecidableEq L] in
/-- **A pure step between two series units is stored**: the arc gate with no marked
monomials, from `p.root^N` to `q.root^N`, whose roots and inverse roots have no negative
exponents, for instance from `1` to `1 + θ − t`. Only the costs of the two roots and their
inverses enter. -/
theorem stored_pureArcGate (p q : ArcCentre L K)
    {bp bp' bq bq' : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ}
    (Hp : ∀ v σ, Bill e v σ (s.h v σ) 0 (bp v σ) (p.root : Puiseux L K))
    (Hp' : ∀ v σ, Bill e v σ (s.h v σ) 0 (bp' v σ) ((p.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (Hq : ∀ v σ, Bill e v σ (s.h v σ) 0 (bq v σ) (q.root : Puiseux L K))
    (Hq' : ∀ v σ, Bill e v σ (s.h v σ) 0 (bq' v σ) ((q.root⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
    (hb : ∀ v σ, arcGateCost v N PEmpty D (10 * wild v N) (bp' v σ) (bq v σ) ≤ s.b v σ)
    (hb' : ∀ v σ, arcGateCost v N PEmpty D (10 * wild v N) (bq' v σ) (bp v σ) ≤ s.b v σ) :
    FullRows.Stored φ s (upU φ (arcGateUnit D hζ hP hT (fun a => a.elim) (fun a => a.elim) p q)) :=
  stored_arcGate φ s D hζ hP hT 0 (fun _ _ a => a.elim) (fun a => a.elim) (β := fun _ _ a => a.elim)
    (fun _ _ a => a.elim) p q Hp Hp' Hq Hq' (fun _ _ a => a.elim) (fun _ _ a => a.elim) hb hb'

end Units

end

end SectionConjecture.LogBound.ScalarGates
