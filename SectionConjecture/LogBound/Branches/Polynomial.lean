import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Uniform control of the equations of the unmarked branch

For Proposition 12.1 we need to vary the parameter in the small disk
without a degree loss in the lifting radius. Integer polynomials are
nonexpanding on the unit ball of an ultrametric normed algebra.
-/

open OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial IsUltrametricDist

namespace SectionConjecture.LogBound.Branches

variable {ι B : Type} [NormedCommRing B]
  {a b : ι → B} {r : ℝ}

theorem prod_le {x y : B} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) :
    ‖x * y‖ ≤ u * v :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

variable [IsUltrametricDist B] in
theorem sum_le {x y : B} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le hx hy)

section
variable [NormOneClass B] [IsUltrametricDist B]

theorem bounded (ha : ∀ i, ‖a i‖ ≤ 1) (P : MvPolynomial ι ℤ) : ‖aeval a P‖ ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C]
    exact norm_intCast_le_one B z
  | add P Q hp hq =>
    rw [map_add]
    exact sum_le hp hq
  | mul_X P i hp =>
    rw [map_mul, aeval_X]
    simpa only [mul_one] using prod_le hp (ha i)

theorem nonexpanding (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hr : 0 ≤ r) (hd : ∀ i, ‖a i - b i‖ ≤ r) (P : MvPolynomial ι ℤ) :
    ‖aeval a P - aeval b P‖ ≤ r := by
  induction P using MvPolynomial.induction_on with
  | C z => simpa only [aeval_C, sub_self, norm_zero]
  | add P Q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact sum_le hp hq
  | mul_X P i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X,
      show aeval a P * a i - aeval b P * b i =
        (aeval a P - aeval b P) * a i + aeval b P * (a i - b i) by ring]
    exact sum_le (by simpa only [mul_one] using prod_le hp (ha i))
      (by simpa only [one_mul] using prod_le (bounded hb P) (hd i))

end

theorem snoc_bound {a : ι → B} {x : B} (ha : ∀ i, ‖a i‖ ≤ r) (hx : ‖x‖ ≤ r) :
    ∀ i, ‖snoc a x i‖ ≤ r
  | none => hx
  | some i => ha i

theorem snoc_sub {x y : B} (ha : ∀ i, ‖a i - b i‖ ≤ r) (hx : ‖x - y‖ ≤ r) :
    ∀ i, ‖snoc a x i - snoc b y i‖ ≤ r
  | none => hx
  | some i => ha i

end SectionConjecture.LogBound.Branches
