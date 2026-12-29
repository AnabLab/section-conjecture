import SectionConjecture.LogBound.SeedEstimates.FinMul

/-!
# Fixed finite frames at a moving sample

Keep the two inverses in the same numbering. The inverse used for the
graded determinant is then the one used for the filtered splitting.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds

variable {m n l : ℕ}

/-- The values of the entries in the original, fixed order. -/
def atFin [M : World] (A : ★(Matrix (Fin m) (Fin n) ℂ)) : Matrix (Fin m) (Fin n) (★ℂ) :=
  Matrix.of fun i j => ☆(A i j)

theorem atFin_mul (m n l : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin m) (Fin n) ℂ))
      (B : ★(Matrix (Fin n) (Fin l) ℂ)), atFin A * atFin B = atFin ☆(A * B) := by
  have step (i : Fin m) (j : Fin l) :
      ∀ᵂ M, ∀ (A : ★(Matrix (Fin m) (Fin n) ℂ)) (B : ★(Matrix (Fin n) (Fin l) ℂ)),
        ☆((A * B) i j) = atFin ☆(A * B) i j := by
    eventually M =>
    intro A B
    unfold atFin
    rw [of_apply]
    transfer +merge
    rfl
  have all := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => step i j
  eventually M =>
  intro _ A B
  unfold atFin
  rw [‡(fin_mul_star m n l)]
  exact Matrix.ext fun i j => ‡all i j A B

theorem atFin_cost (m n : ℕ) (C : ℝ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin m) (Fin n) ℂ)),
      ☆(∀ i j, ‖A i j‖ ≤ C) → MaxEntry Limited (atFin A) := by
  have step (i : Fin m) (j : Fin n) :
      ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin m) (Fin n) ℂ)),
        ☆(∀ k l, ‖A k l‖ ≤ C) → Holds Limited (atFin A i j) := by
    eventually M =>
    intro _ A h
    refine Holds.of_le (‡(limited_fixed C)) ?_
    rw [abv_cnorm]
    unfold cnorm atFin
    rw [of_apply]
    transfer +merge [h]
    exact h i j
  have all := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => step i j
  eventually M =>
  intro _ A h i j
  exact ‡all i j A h

theorem atFin_frame (n : ℕ) (C : ℝ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin n) (Fin n) ℂ)),
      ☆(IsUnit A) → ☆(∀ i j, ‖A i j‖ ≤ C) → ☆(∀ i j, ‖A⁻¹ i j‖ ≤ C) →
      ∃ E : GL (Fin n) (★ℂ), E.val = atFin A ∧ E⁻¹.val = atFin ☆(A⁻¹) ∧ Both Limited E := by
  have step (i j : Fin n) :
      ∀ᵂ M, ☆((1 : Matrix (Fin n) (Fin n) ℂ) i j) =
        atFin ☆(1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    eventually M =>
    simp only [atFin, of_apply]
    transfer +merge
    rfl
  have all := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => step i j
  eventually M =>
  intro _ A ha hf hb
  have one : (1 : Matrix (Fin n) (Fin n) (★ℂ)) =
      atFin ☆(1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [‡(fin_one_star n)]
    exact Matrix.ext fun i j => ‡all i j
  have h := ‡(atFin_mul n n n)
  have r : atFin A * atFin ☆(A⁻¹) = 1 := by
    rw [h, one]
    congr 1
    transfer +merge [ha]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha)
  have s : atFin ☆(A⁻¹) * atFin A = 1 := by
    rw [h, one]
    congr 1
    transfer +merge [ha]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha)
  refine ⟨⟨_, _, r, s⟩, rfl, rfl, ‡(atFin_cost n n C) A hf, ‡(atFin_cost n n C) ☆(A⁻¹) ?_⟩
  transfer +merge [hb]
  exact hb

end SectionConjecture.LogBound.SeedEstimates
