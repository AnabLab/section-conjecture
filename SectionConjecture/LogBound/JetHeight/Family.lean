import SectionConjecture.LogBound.JetHeight.Comparison
import SectionConjecture.LogBound.JetHeight.Minors

/-!
# One bound for the entries and minors in Lemma 12.2

The common affine height used here includes every minor up to the
number of rows. Both row and column selections may be arbitrary,
so no pivot has to be fixed before choosing the centre.
-/

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.JetHeight

open Complexity

noncomputable section

variable {k σ τ : Type} [Field k]

variable {ι : Type}

/-- Index all minors, including the empty one, with arbitrary
orderings and with repetitions allowed. -/
abbrev Minor (τ ι : Type) :=
  Σ n : Fin (Nat.card τ + 1), (Fin n.val → τ) × (Fin n.val → ι)

/-- Entries as one vector. -/
def entries (A : Matrix τ ι k) (j : τ × ι) := A j.1 j.2

/-- All minors of the matrix. -/
def determinants (A : Matrix τ ι k) (j : Minor τ ι) :=
  (A.submatrix j.2.1 j.2.2).det

/-- The joint list of entries and minors. -/
def joint (A : Matrix τ ι k) := Sum.elim (entries A) (determinants A)

section
variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Adjoining all minors to the entries costs a factor depending only on the row count. -/
theorem joint_bound [Finite τ] [Finite ι] (A : Matrix τ ι k) :
    affineHeight (joint A) ≤
      (Nat.card τ : ℝ) ^ 2 + (1 + Nat.card τ) * affineHeight (entries A) := by
  have hx := Set.finite_range (entries A)
  have hm := minors hx (r := fun j : Minor τ ι => j.1.val) (b := Nat.card τ)
    (fun j => Nat.le_of_lt_succ j.1.isLt)
    (fun j => A.submatrix j.2.1 j.2.2) (fun j a b => ⟨(j.2.1 a, j.2.2 b), rfl⟩)
  refine (affineHeight_sumElim_le hx (Set.finite_range (determinants A))).trans ?_
  change affineHeight (determinants A) ≤ _ at hm
  linarith
end

variable {L : Type} [Field L] [CharZero k] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {N m : ℕ} {w : σ → ℕ}

/-- Joint height for a polynomial family with bounded expressions,
with constants x and centre z. The only combinatorial factor here
depends on the number of rows. -/
theorem matrix_bound [Finite σ] [Finite τ] {x : ι → k} (hx : (Set.range x).Finite)
    {p : τ → MvPolynomial σ k} (hp : ∀ i, Built (Set.range x) w (p i) N m)
    (f : k →+* L) (z : σ → L) (d : ℕ) :
    affineHeight (joint (matrix d f z p)) ≤ (Nat.card τ : ℝ) ^ 2 +
      (1 + Nat.card τ) * ((N : ℝ) * 2 * (log 2 + (affineHeight x + affineHeight z))) := by
  have := finite (σ := σ) d
  refine (joint_bound _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact shifted hx (fun j : τ × Column σ d => hp j.1) f z (fun j => j.2.val)

end
end SectionConjecture.LogBound.JetHeight
