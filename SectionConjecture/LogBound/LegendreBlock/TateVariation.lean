import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SymMonodromy
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist

/-!
# The full weight-zero variation before taking the scalar quotient

Fxstart 10–31, [S] 8297–8353. Take the even divided power in the
given coordinates and twist it. The arithmetic transport keeps the
cyclotomic factor while the Betti shifts stay unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Modularity.Pat Matrix

section Iterate

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

private lemma plus_iterate_shift (X : Coeff H n) (k : ℕ) :
    (Coeff.plus^[k] X).shift = X.shift := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Coeff.plus_shift, ih]

private lemma plus_iterate_w (X : Coeff H n) (k : ℕ) :
    (Coeff.plus^[k] X).w = X.w - 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Coeff.plus_w, ih]
    push_cast
    ring

private lemma plus_iterate_B_L (X : Coeff H n) (k : ℕ) :
    (Coeff.plus^[k] X).B.L = X.B.L + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Coeff.plus_B_L, ih, Nat.add_assoc]

private lemma plus_iterate_grade (X : Coeff H n) (k : ℕ) (i : n) :
    (Coeff.plus^[k] X).grade i = X.grade i - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Coeff.plus_grade]
    dsimp only
    rw [ih]
    push_cast
    ring

private lemma plus_iterate_good {X : Coeff H n} (h : X.Good) (k : ℕ) :
    (Coeff.plus^[k] X).Good := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.plus

private lemma plus_iterate_tr_val (X : Coeff H n) (k : ℕ) (s t r) :
    ((Coeff.plus^[k] X).tr s t r).val =
      (algebraMap ℤ_[2] ℚ_[2] (H.chi 2 r).val) ^ k • (X.tr s t r).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Coeff.plus_tr_val, ih, smul_smul, ← pow_succ']

end Iterate

/-- Use a single system for both the horizontal spanning calculation
and the restricted arithmetic marking on the cusp. -/
theorem tate_variation {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (LegendreFamily.line E).H (Fin 2)}
    (h : LegendreFamily.Spec V) (a : ℕ) :
    let W := (Coeff.plus^[a]) (V.sym (2*a))
    W.Good ∧ W.w = 0 ∧ W.B.L = 2*a * V.B.L + a ∧
    (∀ i, W.grade i = a - (i.val : ℤ)) ∧
    Rich W.toArithmeticSystem ∧
    (∀ s t e, (W.shift s t e).val = DP.mat (2*a) (V.shift s t e).val) ∧
    (∀ s t r, (W.tr s t r).val =
      (algebraMap ℤ_[2] ℚ_[2] ((LegendreFamily.line E).H.chi 2 r).val) ^ a •
        DP.mat (2*a) (V.tr s t r).val) := by
  dsimp only
  refine ⟨plus_iterate_good (h.good.sym (2*a)) a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [plus_iterate_w, Coeff.sym_w, h.weight]
    push_cast
    ring
  · rw [plus_iterate_B_L, Coeff.sym_B_L]
  · intro i
    have hi := i.isLt
    rw [plus_iterate_grade, Coeff.sym_grade, h.grade]
    simp only [BinarySym.grade, Matrix.cons_val_zero, Matrix.cons_val_one,
      nsmul_eq_mul, mul_one, mul_zero, add_zero]
    omega
  · unfold Rich
    rw [plus_iterate_shift]
    exact h.rich (2*a)
  · intro s t e
    rw [plus_iterate_shift, Coeff.sym_shift, BinarySym.gl_val]
  · intro s t r
    rw [plus_iterate_tr_val, Coeff.sym_tr, BinarySym.gl_val]

end SectionConjecture.LogBound.LegendreBlock
end
