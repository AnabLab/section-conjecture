import SectionConjecture.LogBound.DigitBlocks.Rows
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# A polynomial test on an arbitrary lift of the short digits

Lemma 20.2 (`lem:nominated`) and Addendum `prop:L202`. The polynomial basis is the one in Theorem 17.4.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}

variable {R T : Type} [CommRing R] [CommRing T]

/-- A falling factorial in each coordinate. This works over a
finite ring even when factorials vanish in it. -/
def term (z : Fin h → R) (m : Fin h → ℕ) : R :=
  ∏ i, ∏ j ∈ Finset.range (m i), (z i - (j : R))

/-- The evaluation map on the coefficient block. -/
def value (z : Fin h → R) : (Request h d → R) →+ R where
  toFun x := ∑ μ, term z μ.exp * x μ
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

/-- Evaluation is natural for every homomorphism of coefficient
rings, including reduction from the full band to a short one. -/
theorem map_value (f : R →+* T) (z : Fin h → R) (x : Request h d → R) :
    f (value z x) = value (f ∘ z) (f ∘ x) := by
  change f (∑ μ, term z μ.exp * x μ) = ∑ μ, term (f ∘ z) μ.exp * f (x μ)
  simp only [map_sum, map_mul, term, map_prod, map_sub, map_natCast, Function.comp_apply]

/-- At nonnegative integral indices the basis agrees with the
integer evaluation matrix, including when a factor vanishes. -/
theorem term_cast (ν μ : Request h d) :
    term (fun i => (ν.exp i : R)) μ.exp =
      (Int.castRingHom R) (evaluation h d ν μ) := by
  rw [term, evaluation, Matrix.of_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial, map_natCast]

/-- The evaluation on the original requested vector is exactly
the row used for the determinant and digit estimates. -/
theorem request (ν : Request h d) (x : Block h d b) :
    value (fun i => (ν.exp i : ZMod (2 ^ b))) x = row ν b x := by
  change (∑ μ, term (fun i => (ν.exp i : ZMod (2 ^ b))) μ.exp * x μ) =
    ∑ μ, (Int.castRingHom (ZMod (2 ^ b))) (evaluation h d ν μ) * x μ
  exact Finset.sum_congr rfl fun μ _ => congrArg (· * x μ) (term_cast ν μ)

/-- The whole reduced evaluation is determined by the short
digits of the argument. -/
theorem reduce (hw : w ≤ b) (ν : Request h d) (z : Fin h → ZMod (2 ^ b))
    (hz : ∀ i, lower hw (z i) = (ν.exp i : ZMod (2 ^ w))) (x : Block h d b) :
    lower hw (value z x) = lower hw (row ν b x) := by
  rw [← request, map_value, map_value]
  have he : lower hw ∘ z = lower hw ∘ (fun i => (ν.exp i : ZMod (2 ^ b))) := by
    funext i
    simp only [Function.comp_apply, map_natCast, hz]
  rw [he]

end
end SectionConjecture.LogBound.ShortTranslations
