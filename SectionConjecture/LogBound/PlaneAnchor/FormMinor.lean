import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A principal open for the smooth plane family

Index one column by each monomial of degree strictly greater than
`3 * (d - 2)`. A monomial of that degree is divisible by a pure
`(d - 1)`-st power. Use the order x, y, z in selecting the partial,
with the coordinates ordered as in the plane equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- The first degree above the three-variable pigeonhole bound. -/
def bound (d : ℕ) : ℕ := 3 * (d - 2) + 1

/-- Take the first available pure power in the order x, y, z. -/
def pivot (d : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 :=
  if d - 1 ≤ m 2 then 2 else if d - 1 ≤ m 0 then 0 else 1

/-- The chosen pure power always divides the column index. -/
theorem pivot_le (d : ℕ) (m : Terms (bound d)) :
    Finsupp.single (pivot d m.val) (d - 1) ≤ m.val := by
  rw [Finsupp.single_le_iff]
  have h := m.property
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ, bound] at h
  unfold pivot
  split_ifs <;> omega

variable {R : Type} [CommRing R]

/-- Multiply the selected partial by the complementary monomial. -/
def column (d : ℕ) (F : MvPolynomial (Fin 3) R) (m : Terms (bound d)) :
    MvPolynomial (Fin 3) R :=
  monomial (m.val - Finsupp.single (pivot d m.val) (d - 1)) 1 * pderiv (pivot d m.val) F

/-- Record the selected multiples in the basis of degree-`bound d` monomials. -/
def matrix (d : ℕ) (F : MvPolynomial (Fin 3) R) :
    Matrix (Terms (bound d)) (Terms (bound d)) R :=
  Matrix.of fun i j => (column d F j).coeff i.val

/-- The determinant over the universal coefficient ring. -/
def test (d : ℕ) (R : Type) [CommRing R] : MvPolynomial (Terms d) R :=
  (matrix d (form (X : Terms d → MvPolynomial (Terms d) R))).det

/-- Homogenize `p_a(x) + p_a(y) = t` in the same coordinate order as the pencil. -/
def deformation (d : ℕ) (a t : ℂ) : MvPolynomial (Fin 3) ℂ :=
  X 2 ^ d + X 0 ^ d - C ((d : ℂ) * a ^ (d - 1)) * (X 2 + X 0) * X 1 ^ (d - 1)
    + C (2 * ((d : ℂ) - 1) * a ^ d - t) * X 1 ^ d

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
