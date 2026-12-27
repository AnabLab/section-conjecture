import SectionConjecture.LogBound.SeedEstimates.FamilyFrames

/-!
# Matrix products on fixed finite numberings

On a fixed finite numbering, the ordinary dot product of the transferred
entries is the transfer of the dot product. The inner dimension may vanish.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Nonstandard

private theorem dot_star {m n l : ℕ} (i : Fin m) (j : Fin l) (s : Finset (Fin n)) :
    ∀ᵂ M, ∀ (A : ★(Matrix (Fin m) (Fin n) ℂ)) (B : ★(Matrix (Fin n) (Fin l) ℂ)),
      ∑ k ∈ s, ☆(A i k) * ☆(B k j) = ☆(∑ k ∈ s, A i k * B k j) := by
  induction s using Finset.induction_on with
  | empty =>
    eventually M =>
    intro A B
    rw [Finset.sum_empty]
    transfer
    rw [Finset.sum_empty]
  | @insert k s hk ih =>
    eventually M =>
    intro A B
    rw [Finset.sum_insert hk, ‡ih A B]
    transfer
    rw [Finset.sum_insert hk]

/-- Multiply two rectangular matrices at ordinary indices. -/
theorem fin_mul_star (m n l : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin m) (Fin n) ℂ)) (B : ★(Matrix (Fin n) (Fin l) ℂ)),
      (Matrix.of fun (i : Fin m) (k : Fin n) => ☆(A i k)) *
        (Matrix.of fun (k : Fin n) (j : Fin l) => ☆(B k j)) =
        (Matrix.of fun (i : Fin m) (j : Fin l) => ☆((A * B) i j)) := by
  have h (i : Fin m) (j : Fin l) :
      ∀ᵂ M, ∀ (A : ★(Matrix (Fin m) (Fin n) ℂ)) (B : ★(Matrix (Fin n) (Fin l) ℂ)),
        ∑ k, ☆(A i k) * ☆(B k j) = ☆((A * B) i j) := by
    eventually M =>
    intro A B
    rw [‡(dot_star (n := n) i j Finset.univ) A B]
    transfer
    rw [Matrix.mul_apply]
  have hh := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h i j
  eventually M =>
  intro _ A B
  ext i j
  rw [Matrix.mul_apply]
  exact ‡hh i j A B

private theorem one_entry_star {n : ℕ} (i j : Fin n) :
    ∀ᵂ M, (1 : Matrix (Fin n) (Fin n) (★ℂ)) i j =
      ☆((1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
  by_cases h : i = j
  · eventually M =>
    rw [Matrix.one_apply, ite_eq_left h]
    transfer
    rw [Matrix.one_apply, ite_eq_left h]
  · eventually M =>
    rw [Matrix.one_apply, ite_eq_right h]
    transfer
    rw [Matrix.one_apply, ite_eq_right h]

/-- The identity on the same fixed numbering. -/
theorem fin_one_star (n : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M], (1 : Matrix (Fin n) (Fin n) (★ℂ)) =
      Matrix.of fun i j : Fin n => ☆((1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
  have h := Filter.eventually_all.2 fun i : Fin n =>
    Filter.eventually_all.2 fun j : Fin n => one_entry_star i j
  eventually M =>
  intro _
  exact Matrix.ext fun i j => ‡h i j

end SectionConjecture.LogBound.SeedEstimates
