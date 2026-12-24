import SectionConjecture.LogBound.ScalarGates.CyclicRadical
import SectionConjecture.LogBound.ScalarGates.Spectral

/-!
# The frames of the scalar transports, with their costs

[S] (`main.tex`, eq:frames-ramp, l.9568–9577): for the moving ramp `u` and
the monomials `m` of positive ramp degree,

  `W_m = ∏_{b ∈ ℤ/N} (1 − ζ^{−b} m^{1/N})^{[G_{m,b}]}`,  `F(u) = (∏_m W_m) F_tr(u)`,
  `F_tr(u) = u^{[T]}`.

All shears commute, so `∏_m W_m` is the character matrix of the joint action of
the shears on the labels, evaluated at the radicals `(1 − ζ^{−b} m^{1/N})^{1/N}`
(as in openai/math `FourierFrames.frameMatrix`). On a joint eigenspace of
frequency `χ` it is `∏_m H_{χ(m,·)}(m^{1/N})` with the cyclic radical products
of `CyclicRadical.lean` (`monomialFrame_eq`).

Costs (`quote_charMatrix_sheetRoot`). If every `m^{1/N}` has, at the place `v`, offset
at most `−4d log ‖N‖_v⁻¹ / N` (at infinity `−2/N`) for the slopes `h`, and the
frequencies of nonzero projectors have vanishing `d`-th cyclic differences
([S] "Application to the frame", l.9738–9748), then the frame and its inverse
have the slopes `h`, no pole, and an offset depending only on `N`, `d` and the
number of monomials. In the shared rows (manuscript/fxgrid.tex l.80–87) this is
the rule "a term of degree `r` in the `N₀`-th root costs `O(r log N₀ / N₀)`
besides the offset", and the condition on `m^{1/N}` is the rule "an algebraic
factor `x^b` costs `(|b|/l) |log |x|_v|` per unit ramp degree".
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]

/-! ### Substitution at infinity -/

section Arch

variable {e : L → ℕ+} {σ : K →+* completedAt none} {h : L → ℝ} {b : ℝ} {f : Puiseux L K}

omit [CharZero K] in
/-- Archimedean cost of substituting `f` into a power series whose coefficients grow
at most like `A e^{i(−b−a)}`, when `f` has offset `b`: the geometric series gives the
offset `log A + log (1 + 1/a)`. -/
theorem bill_plunge_arch (H : Bill e none σ h 0 b f) (hf : Based f) (p : PowerSeries K)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hp : ∀ i : ℕ, ‖σ (PowerSeries.coeff i p)‖ ≤ A * exp (i * (-b - a))) :
    Bill e none σ h 0 (log A + log (1 + 1 / a)) (plunge hf p) := by
  refine bill_closed (Filter.Eventually.of_forall fun n => ?_) (plunge_soon hf p)
  refine bill_sum (p := fun i => log A - i * a) (fun i _ => bill_term H i ?_)
    (fun _ => ?_) (fun hv => (hv rfl).elim)
  · refine (hp i).trans (le_of_eq ?_)
    rw [show log A - (i : ℝ) * a - i * b = log A + i * (-b - a) by ring, exp_add, exp_log hA]
  · rw [exp_add, exp_log hA, exp_log (by positivity)]
    simp_rw [sub_eq_add_neg, exp_add, exp_log hA, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    cases n with
    | zero => simp; positivity
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero]
      have := fee_tail ha n
      rw [add_comm (1 : ℝ)]
      refine add_le_add (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this) le_rfl
      congr 1
      push_cast
      ring

end Arch

/-! ### One monomial: the product over its sheets -/

/-- The offset required of the root `m^{1/N}` of a monomial at the place `v`. -/
def rootCost (v : Option Nat.Primes) (N d : ℕ) : ℝ :=
  if v = none then -2 / N else -(4 * d * wild v N / N)

/-- The offset of the cyclic radical product of one monomial: `log (A_N (1+N))` at
infinity, zero at a finite place. -/
def cycCost (v : Option Nat.Primes) (N : ℕ) [NeZero N] : ℝ :=
  infinity v * log (archConst N * (1 + N))

theorem cycCost_nonneg (v : Option Nat.Primes) : 0 ≤ cycCost v N :=
  mul_nonneg (infinity_nonneg v) (log_nonneg (by
    have := one_le_archConst (N := N)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))

variable {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}
  {f : Puiseux L K}

/-- The cyclic radical product of one monomial, substituted into its root, at every
place ([S] Lemma frames-coeff and "Application to the frame"). -/
theorem bill_plunge_cyclicRadical {ζ : K} (hζ : IsPrimitiveRoot ζ N) {j : ZMod N → ℤ}
    (hj : ∀ b, |j b| ≤ N) (d : ℕ)
    (hjd : Radicals.cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) (hf : Based f)
    (H : Bill e v σ h 0 (rootCost v N d) f) :
    Bill e v σ h 0 (cycCost v N) (plunge hf (cyclicRadical N ζ j)) := by
  by_cases hv : v = none
  · subst v
    have H' : Bill e none σ h 0 (-2 / N) f := by simpa [rootCost] using H
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have := bill_plunge_arch H' hf (cyclicRadical N ζ j)
      (lt_of_lt_of_le one_pos one_le_archConst) (one_div_pos.mpr hN) fun i => by
        refine (norm_coeff_cyclicRadical_arch σ hζ j hj i).trans (le_of_eq ?_)
        congr 2
        field_simp
        ring
    convert this using 1
    rw [cycCost, infinity_none, one_mul, one_div_one_div,
      log_mul (lt_of_lt_of_le one_pos one_le_archConst).ne' (by positivity)]
  · have H' : Bill e v σ h 0 (-(4 * d * wild v N / N)) f := by simpa [rootCost, hv] using H
    have := H'.plunge_finite hf (cyclicRadical N ζ j) hv (c := 0) fun i =>
      (norm_coeff_cyclicRadical_finite hv σ hζ j d hjd i).trans (le_of_eq (by ring_nf))
    simpa [cycCost, infinity, hv] using this

/-! ### The product of the monomial frames -/

variable {A Λ : Type} [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ]

/-- The radical `(1 − ζ^{−b} m^{1/N})^{1/N}` on the sheet `s = (m, b)`. -/
def sheetRoot (N : ℕ) (ζ : K) (f : A → Puiseux L K) (s : A × ZMod N) : (Puiseux L K)ˣ :=
  radical N (HahnSeries.C (-(ζ ^ (-s.2).val)) * f s.1)

/-- `∏_m W_m`: the character matrix of the joint shear action `P` at the sheet radicals.
Here `f m` is the root `m^{1/N}` of the monomial `m`. -/
def monomialFrame (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (f : A → Puiseux L K) :
    Matrix Λ Λ (Puiseux L K) :=
  charMatrix ζ P (fun s => (sheetRoot N ζ f s : Puiseux L K))

/-- The inverse of `∏_m W_m`. -/
def monomialFrameInv (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ) (f : A → Puiseux L K) :
    Matrix Λ Λ (Puiseux L K) :=
  charMatrix ζ P (fun s => (((sheetRoot N ζ f s)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))

theorem monomialFrame_mul_inv {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
    (f : A → Puiseux L K) :
    monomialFrame ζ P f * monomialFrameInv ζ P f = 1 :=
  charMatrix_mul_inv hζ hP (sheetRoot N ζ f)

theorem monomialFrameInv_mul {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
    (f : A → Puiseux L K) :
    monomialFrameInv ζ P f * monomialFrame ζ P f = 1 :=
  charMatrix_inv_mul hζ hP (sheetRoot N ζ f)

omit [Fintype L] [CharZero K] [Fintype Λ] [DecidableEq Λ] in
theorem map_algebraMap_eq_map_C (M : Matrix Λ Λ K) :
    M.map (algebraMap K (Puiseux L K)) = M.map HahnSeries.C := by
  ext x y
  simp [HahnSeries.algebraMap_apply]

omit [Fintype Λ] in
/-- On the joint eigenspace of frequency `χ` the frame (`sgn = 1`) or its inverse
(`sgn = −1`) is the product over the monomials of their cyclic radical products. -/
theorem charMatrix_sheetRoot_eq (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    {f : A → Puiseux L K} (hf : ∀ a, Based (f a)) (sgn : ℤ) :
    charMatrix ζ P (fun s => (((sheetRoot N ζ f s) ^ sgn : (Puiseux L K)ˣ) : Puiseux L K)) =
      ∑ χ : A × ZMod N → ZMod N,
        (∏ a, plunge (hf a) (cyclicRadical N ζ (fun b => sgn * ((χ (a, b)).val : ℤ)))) •
          (projector ζ P χ).map HahnSeries.C := by
  unfold charMatrix
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [map_algebraMap_eq_map_C]
  congr 1
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [plunge_cyclicRadical]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, sheetRoot, mul_comm sgn]

omit [Fintype Λ] in
theorem monomialFrame_eq (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    {f : A → Puiseux L K} (hf : ∀ a, Based (f a)) :
    monomialFrame ζ P f =
      ∑ χ : A × ZMod N → ZMod N,
        (∏ a, plunge (hf a) (cyclicRadical N ζ (fun b => 1 * ((χ (a, b)).val : ℤ)))) •
          (projector ζ P χ).map HahnSeries.C := by
  rw [← charMatrix_sheetRoot_eq ζ P hf 1]
  simp [monomialFrame]

omit [Fintype Λ] in
theorem monomialFrameInv_eq (ζ : K) (P : (A × ZMod N → ZMod N) → Perm Λ)
    {f : A → Puiseux L K} (hf : ∀ a, Based (f a)) :
    monomialFrameInv ζ P f =
      ∑ χ : A × ZMod N → ZMod N,
        (∏ a, plunge (hf a) (cyclicRadical N ζ (fun b => -1 * ((χ (a, b)).val : ℤ)))) •
          (projector ζ P χ).map HahnSeries.C := by
  rw [← charMatrix_sheetRoot_eq ζ P hf (-1)]
  simp [monomialFrameInv]

omit [NeZero N] in
theorem cyclicDifference_iterate_neg (g : ZMod N → ZMod N) (d : ℕ) :
    Radicals.cyclicDifference^[d] (fun b => -g b) =
      fun b => -(Radicals.cyclicDifference^[d] g b) := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : Radicals.cyclicDifference (fun b => -g b) =
        fun b => -(Radicals.cyclicDifference g b) := by
      funext b; simp only [Radicals.cyclicDifference]; abel
    rw [this, ih]

/-- The offset of `∏_m W_m` and of its inverse: the projectors, and at infinity the
cyclic products of the monomials and the number of frequencies. It depends only on `N`
and the number of monomials. -/
def frameCost (v : Option Nat.Primes) (N : ℕ) [NeZero N] (A : Type) [Fintype A] : ℝ :=
  projCost v N (A × ZMod N) + Fintype.card A * cycCost v N +
    infinity v * (Fintype.card (A × ZMod N) * log N)

/-- The cost of the frame of the shared monomials and of its inverse: slopes `h`,
no pole, offset `frameCost`. -/
theorem quote_charMatrix_sheetRoot {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {P : (A × ZMod N → ZMod N) → Perm Λ} (d : ℕ)
    (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
      ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
    {f : A → Puiseux L K} (hf : ∀ a, Based (f a))
    (H : ∀ a, Bill e v σ h 0 (rootCost v N d) (f a)) (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    Quote e v σ h 0 (frameCost v N A)
      (charMatrix ζ P (fun s => (((sheetRoot N ζ f s) ^ sgn : (Puiseux L K)ˣ) :
        Puiseux L K))) := by
  rw [charMatrix_sheetRoot_eq ζ P hf sgn]
  have hterm : ∀ χ : A × ZMod N → ZMod N,
      Quote e v σ h 0 (projCost v N (A × ZMod N) + Fintype.card A * cycCost v N)
        ((∏ a, plunge (hf a) (cyclicRadical N ζ (fun b => sgn * ((χ (a, b)).val : ℤ)))) •
          (projector ζ P χ).map HahnSeries.C) := by
    intro χ
    by_cases hχ : projector ζ P χ = 0
    · rw [hχ, Matrix.map_zero _ (map_zero _), smul_zero]
      exact quote_zero
    have hprod : Bill e v σ h 0 (Fintype.card A * cycCost v N)
        (∏ a, plunge (hf a) (cyclicRadical N ζ (fun b => sgn * ((χ (a, b)).val : ℤ)))) := by
      have := bill_prod (s := Finset.univ) (r := fun _ => (0 : L → ℤ))
        (p := fun _ => cycCost v N) fun a _ => bill_plunge_cyclicRadical hζ
          (j := fun b => sgn * ((χ (a, b)).val : ℤ)) (fun b => by
            rcases hs with rfl | rfl <;>
            · simp only [one_mul, neg_one_mul, abs_neg, Nat.abs_cast]
              exact_mod_cast (ZMod.val_lt _).le)
          d (by
            have h0 := hdiff χ hχ a
            rcases hs with rfl | rfl
            · simpa using h0
            · have : (fun b => (((-1 : ℤ) * ((χ (a, b)).val : ℤ) : ℤ) : ZMod N)) =
                  fun b => -χ (a, b) := by
                funext b; push_cast; simp
              rw [this, cyclicDifference_iterate_neg, h0]
              funext b; simp)
          (hf a) (H a)
      simpa [Finset.sum_const, Finset.card_univ] using this
    simpa [add_comm] using hprod.smul (quote_projector σ hζ P χ)
  refine quote_sum (p := fun _ => projCost v N (A × ZMod N) + Fintype.card A * cycCost v N)
    (fun χ _ => hterm χ) (fun hv => ?_) (fun hv χ _ => ?_)
  · subst v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, frameCost, infinity_none, one_mul,
      exp_add (_ + _), mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (exp_pos _).le
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.log_pow,
      exp_log (by exact_mod_cast pow_pos (NeZero.pos N) _)]
  · simp [frameCost, infinity, hv]

end

end SectionConjecture.LogBound.ScalarGates
