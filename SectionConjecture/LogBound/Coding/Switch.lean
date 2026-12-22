import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The polynomial for two coalescing endpoint values

Lemma 18.1 and addendum Proposition 31. We use two integral variables for
the interpolation polynomial. For the sharp order of vanishing we use
iterated power series, first in u and then in x = w₀ − 1.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

/-- Equation (18.1) (`eq:switch`), in the two variables w₀ and u. -/
def switchPoly (R : ℕ) : MvPolynomial (Fin 2) ℤ :=
  let w : MvPolynomial (Fin 2) ℤ := MvPolynomial.X (0 : Fin 2)
  let u : MvPolynomial (Fin 2) ℤ := MvPolynomial.X (1 : Fin 2)
  (1 - (1 - w) ^ R) * (w - 1 + u) ^ R *
    ∑ j ∈ Finset.range R, MvPolynomial.C ((R + j - 1).choose j : ℤ) *
      (1 - w) ^ j * u ^ (R - 1 - j)

open MvPolynomial in
/-- **Open.** Lemma 18.1 (`lem:switch`), addendum Proposition 31(i).
The initial zero and the order R zero along the moving endpoint. -/
theorem switch_degree_and_dvd {R : ℕ} (hR : 1 ≤ R) :
    (switchPoly R).totalDegree ≤ 3 * R - 1 ∧
    X 0 * (X 0 - 1 + X 1) ^ R ∣ switchPoly R := by
  sorry

open MvPolynomial in
/-- **Open.** Lemma 18.1 (`lem:switch`), addendum Proposition 31(ii).
Integral congruence at the final endpoint, including the locus u = 0. -/
theorem switch_congr {R : ℕ} (hR : 1 ≤ R) :
    (X 0 - 1) ^ R ∣ switchPoly R - X 1 ^ (2 * R - 1) := by
  sorry

open PowerSeries in
/-- **Open.** Lemma 18.1 (`lem:switch`), addendum Proposition 31(iii).
In F⟦u⟧⟦x⟧ the intersection of the two-generator ideal with the coefficient
ring F⟦u⟧ is exactly the multiples of u^(2R−1). -/
theorem switch_intersection {F : Type*} [Field F] [CharZero F] {R : ℕ} (hR : 1 ≤ R)
    (a : PowerSeries F) :
    (∃ G H : PowerSeries (PowerSeries F),
      C a = (X + C X) ^ R * G + X ^ R * H) ↔ X ^ (2 * R - 1) ∣ a := by
  sorry

end

end SectionConjecture.LogBound.Coding
