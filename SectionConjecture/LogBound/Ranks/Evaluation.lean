import SectionConjecture.LogBound.Requests
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Evaluating polynomials in a digit interval

The evaluation matrix is independent of the digit width. No determinant
unit condition is required, even at the prime two. The polynomial
coordinates in this calculation are in the falling factorial basis.
-/

namespace SectionConjecture.LogBound.Ranks

open Request Matrix
open scoped Classical

noncomputable section

variable {h d : ℕ}

/-- Evaluation at the requests of §16. Column μ is the product
of the univariate falling factorials of orders μᵢ. -/
def evaluation (h d : ℕ) : Matrix (Request h d) (Request h d) ℤ :=
  Matrix.of fun ν μ => ∏ i, ((ν.exp i).descFactorial (μ.exp i) : ℤ)

/-- Theorem 17.4 (`thm:short`), triangular support of the evaluation
matrix. A nonzero term forces νᵢ ≤ (σν)ᵢ for every ν,i. Sum over ν
for each i and use invariance under the permutation. -/
theorem perm_eq_one (σ : Equiv.Perm (Request h d))
    (hn : (∏ ν, evaluation h d (σ ν) ν) ≠ 0) : σ = 1 := by
  sorry

def denominator (h d : ℕ) : ℕ := ∏ ν : Request h d, ∏ i, (ν.exp i).factorial

theorem denominator_pos (h d : ℕ) : 0 < denominator h d :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Theorem 17.4 (`thm:short`), the determinant computation. Expand
by `Matrix.det_apply'`, use `perm_eq_one`, then
`Nat.descFactorial_self`. This includes empty variable lists. -/
theorem det_evaluation (h d : ℕ) :
    (evaluation h d).det = (denominator h d : ℤ) := by
  sorry

/-- One digit interval of width b. -/
abbrev Block (h d b : ℕ) := Request h d → ZMod (2 ^ b)

abbrev Tests (h d : ℕ) := ∀ b : ℕ, AddSubgroup (Block h d b)

def row (ν : Request h d) (b : ℕ) : Block h d b →+ ZMod (2 ^ b) where
  toFun x := ((Int.castRingHom (ZMod (2 ^ b))).mapMatrix (evaluation h d)).mulVec x ν
  map_zero' := by simp
  map_add' x y := by simp only [Matrix.mulVec_add, Pi.add_apply]

def test (ν : Request h d) : Tests h d := fun b => (row ν b).ker

/-- Theorem 17.4 (`thm:short`), clearing denominators. Membership
in every kernel says that the matrix-vector product is zero. Apply
the adjugate and `det_evaluation` over ZMod without cancellation. -/
theorem annihilate {b : ℕ} {x : Block h d b}
    (hx : ∀ ν, x ∈ test ν b) : denominator h d • x = 0 := by
  sorry

/-- Theorem 17.4 (`thm:short`), a uniform bound in a product of
cyclic groups. Embed the subgroup in the product of the n-torsion
sets, using `IsAddCyclic.card_nsmul_eq_zero_le` on each factor. -/
theorem card_annihilated {b n : ℕ} (hn : 0 < n) (S : AddSubgroup (Block h d b))
    (hs : ∀ x ∈ S, n • x = 0) : Nat.card S ≤ n ^ count h d := by
  sorry

/-- The bound depends on h,d only, independently of b. -/
theorem bounded_kernel (h d b : ℕ) :
    Nat.card ((Finset.univ.inf (test (h := h) (d := d))) b) ≤
      denominator h d ^ count h d := by
  apply card_annihilated (denominator_pos h d)
  intro x hx
  apply annihilate
  intro ν
  exact (Finset.inf_le (f := test) (Finset.mem_univ ν) b) hx

end
end SectionConjecture.LogBound.Ranks
