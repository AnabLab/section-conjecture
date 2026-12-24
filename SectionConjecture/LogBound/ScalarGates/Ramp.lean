import SectionConjecture.LogBound.ScalarGates.Frame
import SectionConjecture.LogBound.ScalarGates.Taylor
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Transport

/-!
# The translation frame, the whole frame, and its Taylor gate

[S] (`main.tex`, l.9562–9577): for a pure logarithmic system moving in `z`,
`F_tr(z) = z^{[T]} = ∑_j P_j(T) (z^{1/N})^j`; for an extension moving in the ramp,
`F = (∏_m W_m) F_tr`. Here the moving coordinate is a variable `a` of `L`, with marked
root `X_a^{k/e_a}` (`k = e_a / N`), so `F_tr` is the character matrix of the
translation action at the monomial `X^{k δ_a}` (`transFrame`).

`F_tr` has no pole and `F_tr⁻¹` a pole of order below `N k` in `a`; both cost the
projectors and, at infinity, `log N` (`quote_transFrame`, `quote_transFrameInv`).

The Taylor gate of the frame between the endpoint variables `a` and `b`
(`rampGate`) expands `F` at `X_b (1+y)` and `F⁻¹` at `X_a (1+x)` with openai/math's
`slide`; the centres are `X_a` and `X_b`, so the re-expansion involves only
`X_b / X_a`, with a pole of order `O(D)` in `a` (`bill_ratio_pow`, `bill_ratio_sub_one_pow`).
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] {N : ℕ} [NeZero N]

/-! ### Monomials -/

/-- The monomial `X^i` as a unit. -/
def monomial (i : L → ℤ) : (Puiseux L K)ˣ where
  val := HahnSeries.single i 1
  inv := HahnSeries.single (-i) 1
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul,
    HahnSeries.single_zero_one]
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul,
    HahnSeries.single_zero_one]

omit [Fintype L] in
theorem monomial_inv (i : L → ℤ) : (monomial i)⁻¹ = (monomial (-i) : (Puiseux L K)ˣ) :=
  Units.ext rfl

omit [Fintype L] in
theorem monomial_mul (i j : L → ℤ) :
    monomial i * monomial j = (monomial (i + j) : (Puiseux L K)ˣ) :=
  Units.ext (by
    simp only [Units.val_mul, monomial, HahnSeries.single_mul_single, one_mul])

omit [Fintype L] in
theorem val_monomial_pow (i : L → ℤ) (n : ℕ) :
    ((monomial i ^ n : (Puiseux L K)ˣ) : Puiseux L K) = HahnSeries.single (n • i) 1 := by
  induction n with
  | zero => simp [monomial]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, monomial, Units.val_mk, HahnSeries.single_mul_single,
      one_mul, succ_nsmul]

variable {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}

/-- A monomial costs nothing at slopes `h ≥ 0` once its pole is paid. -/
theorem bill_monomial {i m : L → ℤ} (hm : 0 ≤ i + m) (hh : 0 ≤ h) :
    Bill e v σ h m 0 (HahnSeries.single i (1 : K)) := by
  refine bill_single hm ?_
  rw [map_one, norm_one, zero_add, one_le_exp_iff]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (hh j) (Nat.cast_nonneg _)) (by exact_mod_cast hm j)

/-! ### The translation frame -/

variable [CharZero K] [DecidableEq L] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `F_tr = z^{[T]}` for the moving variable `a`, whose marked root is `X^{k δ_a}`. -/
def transFrame (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    Matrix Λ Λ (Puiseux L K) :=
  charMatrix ζ T (fun _ => ((monomial (Pi.single a k) : (Puiseux L K)ˣ) : Puiseux L K))

/-- `F_tr⁻¹`. -/
def transFrameInv (ζ : K) (T : (Unit → ZMod N) → Perm Λ) (a : L) (k : ℤ) :
    Matrix Λ Λ (Puiseux L K) :=
  charMatrix ζ T (fun _ => ((monomial (-Pi.single a k) : (Puiseux L K)ˣ) : Puiseux L K))

omit [Fintype L] in
theorem transFrame_mul_inv {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (a : L) (k : ℤ) :
    transFrame ζ T a k * transFrameInv ζ T a k = 1 := by
  have := charMatrix_mul_inv hζ hT (fun _ : Unit => (monomial (Pi.single a k) : (Puiseux L K)ˣ))
  rw [transFrame, transFrameInv]
  simpa only [monomial_inv] using this

omit [Fintype L] in
theorem transFrameInv_mul {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (a : L) (k : ℤ) :
    transFrameInv ζ T a k * transFrame ζ T a k = 1 := by
  have := charMatrix_inv_mul hζ hT (fun _ : Unit => (monomial (Pi.single a k) : (Puiseux L K)ˣ))
  rw [transFrame, transFrameInv]
  simpa only [monomial_inv] using this

/-- The offset of the translation frame: the projectors and, at infinity, the `N`
frequencies. -/
def transCost (v : Option Nat.Primes) (N : ℕ) : ℝ :=
  projCost v N Unit + infinity v * log N

omit [DecidableEq L] in
/-- The character matrix of a single monomial `X^i`: its pole `m` must pay for
`X^{n i}`, `n < N`. -/
theorem quote_charMatrix_monomial {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (T : (Unit → ZMod N) → Perm Λ) {i m : L → ℤ} (hm : ∀ n < N, 0 ≤ n • i + m)
    (hh : 0 ≤ h) :
    Quote e v σ h m (transCost v N)
      (charMatrix ζ T (fun _ => ((monomial i : (Puiseux L K)ˣ) : Puiseux L K))) := by
  unfold charMatrix
  have hterm : ∀ j : Unit → ZMod N, Quote e v σ h m (projCost v N Unit)
      ((∏ u, ((monomial i : (Puiseux L K)ˣ) : Puiseux L K) ^ (j u).val) •
        (projector ζ T j).map (algebraMap K (Puiseux L K))) := by
    intro j
    rw [Fintype.prod_unique, ← Units.val_pow_eq_pow_val, val_monomial_pow,
      map_algebraMap_eq_map_C]
    simpa using (bill_monomial (e := e) (σ := σ) (hm _ (ZMod.val_lt (j default))) hh).smul
      (quote_projector σ hζ T j)
  refine quote_sum (p := fun _ => projCost v N Unit) (fun j _ => hterm j) (fun hv => ?_)
    (fun hv j _ => ?_)
  · subst v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, transCost, infinity_none, one_mul,
      exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (exp_pos _).le
    rw [Fintype.card_fun, ZMod.card, Fintype.card_unit, pow_one,
      exp_log (by exact_mod_cast NeZero.pos N)]
  · simp [transCost, infinity, hv]

theorem quote_transFrame {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (T : (Unit → ZMod N) → Perm Λ) (a : L) {k : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) :
    Quote e v σ h 0 (transCost v N) (transFrame ζ T a k) :=
  quote_charMatrix_monomial hζ T (fun n _ => by
    rw [add_zero]
    exact nsmul_nonneg (Pi.single_nonneg.2 hk) n) hh

theorem quote_transFrameInv {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (T : (Unit → ZMod N) → Perm Λ) (a : L) {k : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) :
    Quote e v σ h (Pi.single a (N * k)) (transCost v N) (transFrameInv ζ T a k) :=
  quote_charMatrix_monomial hζ T (fun n hn => by
    intro j
    by_cases hj : j = a
    · subst hj
      rw [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_same,
        smul_neg, nsmul_eq_mul, Pi.zero_apply]
      have : (n : ℤ) ≤ N := by exact_mod_cast hn.le
      nlinarith
    · simp [Pi.single_eq_of_ne hj]) hh

/-! ### The whole frame -/

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `F = (∏_m W_m) F_tr`. -/
def rampFrame (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
    (f : A → Puiseux L K) (a : L) (k : ℤ) : Matrix Λ Λ (Puiseux L K) :=
  monomialFrame ζ P f * transFrame ζ T a k

/-- `F⁻¹ = F_tr⁻¹ (∏_m W_m)⁻¹`. -/
def rampFrameInv (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (T : (Unit → ZMod N) → Perm Λ)
    (f : A → Puiseux L K) (a : L) (k : ℤ) : Matrix Λ Λ (Puiseux L K) :=
  transFrameInv ζ T a k * monomialFrameInv ζ P f

section Inverse

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N) {P : (A × ZMod N → ZMod N) → Perm Λ}
  (hP : ∀ d d', P (d + d') = P d * P d') {T : (Unit → ZMod N) → Perm Λ}
  (hT : ∀ d d', T (d + d') = T d * T d')
include hζ hP hT

theorem rampFrame_mul_inv (f : A → Puiseux L K) (a : L) (k : ℤ) :
    rampFrame ζ P T f a k * rampFrameInv ζ P T f a k = 1 := by
  rw [rampFrame, rampFrameInv, Matrix.mul_assoc, ← Matrix.mul_assoc (transFrame ζ T a k),
    transFrame_mul_inv hζ hT, Matrix.one_mul, monomialFrame_mul_inv hζ hP]

theorem rampFrameInv_mul (f : A → Puiseux L K) (a : L) (k : ℤ) :
    rampFrameInv ζ P T f a k * rampFrame ζ P T f a k = 1 := by
  rw [rampFrame, rampFrameInv, Matrix.mul_assoc, ← Matrix.mul_assoc (monomialFrameInv ζ P f),
    monomialFrameInv_mul hζ hP, Matrix.one_mul, transFrameInv_mul hζ hT]

end Inverse

/-- The offset of the whole frame and of its inverse. -/
def rampCost (v : Option Nat.Primes) (N : ℕ) [NeZero N] (A : Type) [Fintype A] : ℝ :=
  frameCost v N A + transCost v N

section Cost

variable {ζ : K} (hζ : IsPrimitiveRoot ζ N) {P : (A × ZMod N → ZMod N) → Perm Λ} (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (T : (Unit → ZMod N) → Perm Λ) {f : A → Puiseux L K} (hf : ∀ a, Based (f a))
  (H : ∀ a, Bill e v σ h 0 (rootCost v N d) (f a)) (a : L) {k : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h)
include hζ hdiff hf H hk hh

theorem quote_rampFrame : Quote e v σ h 0 (rampCost v N A) (rampFrame ζ P T f a k) := by
  have H1 := quote_charMatrix_sheetRoot hζ d hdiff hf H 1 (Or.inl rfl)
  simp only [zpow_one] at H1
  simpa [rampFrame, monomialFrame, rampCost] using
    H1.mul (quote_transFrame (e := e) (σ := σ) hζ T a hk hh)

theorem quote_rampFrameInv :
    Quote e v σ h (Pi.single a (N * k)) (rampCost v N A) (rampFrameInv ζ P T f a k) := by
  have H1 := quote_charMatrix_sheetRoot hζ d hdiff hf H (-1) (Or.inr rfl)
  simp only [zpow_neg, zpow_one] at H1
  simpa [rampFrameInv, monomialFrameInv, rampCost, add_comm] using (quote_transFrameInv (e := e) (σ := σ) hζ T a hk hh).mul H1

end Cost

end

end SectionConjecture.LogBound.ScalarGates
