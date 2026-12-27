import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import SectionConjecture.LogBound.GeneratingLine.Pullback

/-! The multiplicity at the cusp and the auxiliary value. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

namespace Formula

variable (P : Formula c v)

omit [Fintype ι] in
/-- Evaluation of the coordinate numerator away from the poles. -/
theorem eval_num (b : ι → ℂ) (i : ι) {w : ℂ} (hw : aeval w P.D ≠ 0) :
    (P.num b i).eval w = P.atPoint b w i * aeval w P.D := by
  simp only [num, atPoint, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_map_algebraMap]
  conv_rhs => rw [add_mul, div_mul_cancel₀ _ hw]

/-- Evaluation of the homogenized pullback at a regular point of the formula. -/
theorem eval_cleared (g : MvPolynomial ι ℂ) (b : ι → ℂ) {w : ℂ}
    (hw : aeval w P.D ≠ 0) :
    (P.cleared g b).eval w =
      aeval w P.D ^ g.totalDegree * MvPolynomial.eval (P.atPoint b w) g := by
  rw [cleared, eval_finsetSum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_map_algebraMap, eval_prod,
    P.eval_num b _ hw, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum _ _ (aeval w P.D),
    ← Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)]
  conv_rhs => rw [← Nat.sub_add_cancel (MvPolynomial.le_totalDegree hd), pow_add]
  ring

omit [Fintype ι] in
private lemma aeval_D_zero : aeval (0 : ℂ) P.D ≠ 0 := by
  have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (0 : E) P.D
  rw [map_zero] at h
  rw [h]
  exact (map_ne_zero_iff _ (algebraMap E ℂ).injective).mpr P.at_zero

omit [Fintype ι] in
private lemma aeval_D_one : aeval (1 : ℂ) P.D ≠ 0 := by
  have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : E) P.D
  rw [map_one] at h
  rw [h]
  exact (map_ne_zero_iff _ (algebraMap E ℂ).injective).mpr P.at_one

/-- A coordinate factor contributes its numerator to the cleared polynomial. -/
theorem cleared_X_mul (i : ι) (g : MvPolynomial ι ℂ) (b : ι → ℂ) :
    P.cleared (MvPolynomial.X i * g) b = P.num b i * P.cleared g b := by
  by_cases hg : g = 0
  · simp [hg, cleared]
  have hD : P.D.map (algebraMap E ℂ) ≠ 0 := by
    intro h
    apply P.aeval_D_zero
    rw [← eval_map_algebraMap, h, eval_zero]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Polynomial.finite_setOfPred_isRoot hD).infinite_compl.mono ?_
  intro w hw
  have h : aeval w P.D ≠ 0 := by
    rw [← eval_map_algebraMap]
    exact hw
  change (P.cleared (MvPolynomial.X i * g) b).eval w = _
  rw [P.eval_cleared _ _ h, eval_mul, P.eval_num _ _ h, P.eval_cleared _ _ h,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i) hg,
    MvPolynomial.totalDegree_X, pow_add, pow_one, map_mul, MvPolynomial.eval_X]
  ring

omit [Fintype ι] in
private lemma at_auxiliary (b : ι → ℂ) :
    P.atPoint b 1 = algebraMap E ℂ ∘ c := by
  have h (f : E[X]) : aeval (1 : ℂ) f = algebraMap E ℂ (f.eval 1) := by
    simpa only [map_one] using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : E) f
  have hd := P.aeval_D_one
  rw [h] at hd
  funext i
  simp only [atPoint, Function.comp_apply, h, P.cancel, P.aux, map_neg, map_sub, map_mul]
  field_simp
  ring

omit [Fintype ι] in
private lemma split_vertical (b : ι → ℂ) (i : ι) (hb : b i = 0) (hv : v i = 1) :
    ∃ R : ℂ[X], P.num b i = X * R ∧ R.eval 0 ≠ 0 := by
  refine ⟨P.D.map (algebraMap E ℂ) + X * (P.A i).map (algebraMap E ℂ), ?_, ?_⟩
  · simp only [num, hb, hv, map_one, map_zero, zero_add, mul_one, mul_zero, add_zero]
    ring
  · simpa using P.aeval_D_zero

/-- The two vertical factors each contribute exactly one zero at the origin,
and the diagonal auxiliary value is still regular after dividing them out. -/
theorem zero_two (x : ι → ℂ) (l r : ι) (_hlr : l ≠ r)
    (xl : x l = 0) (xr : x r = 0) (vl : v l = 1) (vr : v r = 1)
    (g : MvPolynomial ι ℂ)
    (face : ∃ h : MvPolynomial ι ℂ,
      g = MvPolynomial.X l * MvPolynomial.X r * h ∧ MvPolynomial.eval x h ≠ 0)
    (aux : MvPolynomial.eval (algebraMap E ℂ ∘ c) g ≠ 0) :
    ∃ Q : ℂ[X], P.cleared g x = X^2 * Q ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 := by
  -- Multiplicity only uses the two displayed factors, even if the indices coincide.
  obtain ⟨h, hgh, hx⟩ := face
  obtain ⟨L, hL, hL₀⟩ := P.split_vertical x l xl vl
  obtain ⟨R, hR, hR₀⟩ := P.split_vertical x r xr vr
  have eq : P.cleared g x = X^2 * (L * R * P.cleared h x) := by
    rw [hgh, mul_assoc, P.cleared_X_mul, P.cleared_X_mul, hL, hR]
    ring
  refine ⟨L * R * P.cleared h x, eq, ?_, ?_⟩
  · have hx₀ : P.atPoint x 0 = x := by funext i; simp [atPoint]
    rw [eval_mul, eval_mul, P.eval_cleared _ _ P.aeval_D_zero, hx₀]
    exact mul_ne_zero (mul_ne_zero hL₀ hR₀) (mul_ne_zero (pow_ne_zero _ P.aeval_D_zero) hx)
  · have hne : (P.cleared g x).eval 1 ≠ 0 := by
      rw [P.eval_cleared _ _ P.aeval_D_one, P.at_auxiliary]
      exact mul_ne_zero (pow_ne_zero _ P.aeval_D_one) aux
    rw [eq, eval_mul, eval_pow, eval_X, one_pow, one_mul] at hne
    exact hne

end Formula

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
