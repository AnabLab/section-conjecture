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
  have hle : ∀ ν i, ν.exp i ≤ (σ ν).exp i := fun ν i => by
    have h1 := Finset.prod_ne_zero_iff.1 hn ν (Finset.mem_univ _)
    simp only [evaluation, of_apply, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt, not_exists,
      not_lt] at h1
    exact h1 i
  refine Equiv.ext fun ν => (Request.ext fun i => ?_).symm
  have hs : ∑ μ : Request h d, μ.exp i = ∑ μ : Request h d, (σ μ).exp i :=
    (Equiv.sum_comp σ (fun μ : Request h d => μ.exp i)).symm
  exact (Finset.sum_eq_sum_iff_of_le fun μ _ => hle μ i).1 hs ν (Finset.mem_univ _)

def denominator (h d : ℕ) : ℕ := ∏ ν : Request h d, ∏ i, (ν.exp i).factorial

theorem denominator_pos (h d : ℕ) : 0 < denominator h d :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Theorem 17.4 (`thm:short`), the determinant computation. Expand
by `Matrix.det_apply'`, use `perm_eq_one`, then
`Nat.descFactorial_self`. This includes empty variable lists. -/
theorem det_evaluation (h d : ℕ) :
    (evaluation h d).det = (denominator h d : ℤ) := by
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp [evaluation, denominator, Nat.descFactorial_self]
  · intro σ _ hσ
    by_contra hne
    exact hσ (perm_eq_one σ (fun h0 => hne (by rw [h0, mul_zero])))
  · simp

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
  set A := (Int.castRingHom (ZMod (2 ^ b))).mapMatrix (evaluation h d)
  have hA : A *ᵥ x = 0 := funext hx
  have hdet : A.det = (denominator h d : ZMod (2 ^ b)) := by
    rw [show A.det = _ from (RingHom.map_det _ _).symm, det_evaluation]
    simp
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ b)), ← hdet, ← Matrix.one_mulVec x,
    ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, hA,
    Matrix.mulVec_zero]

/-- Theorem 17.4 (`thm:short`), a uniform bound in a product of
cyclic groups. Embed the subgroup in the product of the n-torsion
sets, using `IsAddCyclic.card_nsmul_eq_zero_le` on each factor. -/
theorem card_annihilated {b n : ℕ} (hn : 0 < n) (S : AddSubgroup (Block h d b))
    (hs : ∀ x ∈ S, n • x = 0) : Nat.card S ≤ n ^ count h d := by
  classical
  let T : Finset (Block h d b) :=
    Fintype.piFinset fun _ => Finset.univ.filter fun a : ZMod (2 ^ b) => n • a = 0
  calc
    Nat.card S = Nat.card (S : Set (Block h d b)) := rfl
    _ ≤ Nat.card (T : Set (Block h d b)) :=
      Nat.card_mono T.finite_toSet fun x hx => by
        simp only [T, Finset.coe_filter, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
          Set.mem_ofPred_eq, forall_const, Finset.mem_univ, true_and]
        intro ν
        exact congrFun (hs x hx) ν
    _ = ∏ _ : Request h d, (Finset.univ.filter fun a : ZMod (2 ^ b) => n • a = 0).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
    _ ≤ n ^ count h d := by
      rw [count, ← Finset.card_univ]
      exact Finset.prod_le_pow_card _ _ _ fun _ _ => IsAddCyclic.card_nsmul_eq_zero_le hn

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
