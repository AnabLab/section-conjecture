import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Defs

/-!
# Constant jets with a long denominator

Sections 18.2–18.3 and addendum Lemma 5. The coefficient m/D is encoded
by an integral polynomial vanishing at zero whose jet at 1/D is constant.
-/

open Polynomial

namespace SectionConjecture.LogBound.Coding

noncomputable section

/-- The expansion of E in addendum Lemma 5, indexed by j starting at zero. -/
def encode (m : ℤ) (D R : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range R,
    C (m * (-1) ^ j * (R.choose (j + 1) : ℤ) * (D : ℤ) ^ j) * X ^ (j + 1)

/-- **Open.** §§18.2–18.3 (the coordinate c = 1/D), addendum Lemma 5
(`lem:encode`). The cost of encoding one coefficient, including its degree
and the estimate used to choose the digit lengths. -/
theorem encode_bounds (m : ℤ) {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (encode m D R).coeff 0 = 0 ∧ (encode m D R).natDegree ≤ R ∧
    ∀ i, |(encode m D R).coeff i| ≤ |m| * 2 ^ R * (D : ℤ) ^ (R - 1) := by
  sorry

/-- **Open.** §§18.2–18.3, addendum Lemma 5 (`lem:encode`). Over the
rationals the polynomial agrees to order R with the constant m/D at 1/D. -/
theorem encode_jet (m : ℤ) {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    let e := (encode m D R).map (Int.castRingHom ℚ)
    e = C ((m : ℚ) / D) * (1 - (1 - C (D : ℚ) * X) ^ R) ∧
      (X - C ((D : ℚ)⁻¹)) ^ R ∣ e - C ((m : ℚ) / D) := by
  sorry

end

end SectionConjecture.LogBound.Coding
