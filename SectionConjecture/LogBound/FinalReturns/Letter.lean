import SectionConjecture.LogBound.PolynomialCopies.Effects

/-!
# The common sheet polynomial on a scalar list

Section 18, finite frame. An active monomial contributes
one sheet at a time, with a common factor of degree D−1.
The coefficients are arbitrary over the finite ring.
-/

namespace SectionConjecture.LogBound.FinalReturns

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open MvPolynomial

variable {Q X A : Type} [Fintype X] [CommRing A]
    (q : X → A) (a : Q →₀ ℕ) (t : A) (D : ℕ)

/-- Contribution of all N slots to one output. -/
def letter : (X → A) →+ MvPolynomial Q A where
  toFun z := ∑ i, C (z i) * (C (q i) * (dot a MvPolynomial.X - C t) ^ (D - 1))
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

/-- The sheet acts below the output cutoff in the manuscript. -/
theorem bound (z : X → A) : (letter q a t D z).totalDegree ≤ D - 1 := by
  have he : (dot a MvPolynomial.X - C t).totalDegree ≤ 1 := by
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · simpa using totalDegree_dot_pow (A := A) a 1
    · simp
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ he).trans (Nat.mul_one _).le)

/-- The column map for a residue with arbitrary exponent. -/
def addColumn (e : A) (d : ℕ) : (X → A) →+ (Mon Q d → A) where
  toFun z := coeffVec d (e • letter q a t D z)
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, smul_add, map_add]

/-- No discarded coefficient enters the operation on these columns. -/
theorem addColumn_eq [Finite Q] (e : A) {d : ℕ} (hd : D - 1 ≤ d) (z : X → A) :
    fromCoeffs (addColumn q a t D e d z) = e • letter q a t D z :=
  fromCoeffs_coeffVec ((totalDegree_smul_le ..).trans ((bound q a t D z).trans hd))

end
end SectionConjecture.LogBound.FinalReturns
