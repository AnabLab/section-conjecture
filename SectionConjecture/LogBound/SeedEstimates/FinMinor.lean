import SectionConjecture.LogBound.SeedEstimates.MinorFrames
import SectionConjecture.LogBound.SeedEstimates.FinDet
import SectionConjecture.LogBound.SeedEstimates.FinShift
import SectionConjecture.LogBound.SeedEstimates.MinorCost

/-!
# Graded minors at an internal point of a punctured disk

Smallness is used to enter the ordinary disk. The power of the
reciprocal radius belongs to a separate, larger cost class.
The chosen row and column indices are fixed throughout.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open FlagInterpolation

variable {m n l : ℕ} {c : ℝ}

theorem atFin_minor (rows : Fin l → Fin n) (cols : Fin l → Fin m) (hc : 0 < c) (b : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ (z : ★ℂ) (U : ★(Matrix (Fin n) (Fin m) ℂ)),
        z ≠ 0 → Holds p z⁻¹ → ☆(c * ‖z‖ ^ b ≤ ‖(U.submatrix rows cols).det‖) →
        ((atFin U).submatrix rows cols).det ≠ 0 ∧
          Holds p ((atFin U).submatrix rows cols).det⁻¹ := by
  have step (i j : Fin l) :
      ∀ᵂ M, ∀ U : ★(Matrix (Fin n) (Fin m) ℂ),
        atFin U (rows i) (cols j) = atFin ☆(U.submatrix rows cols) i j := by
    eventually M =>
    intro U
    simp only [atFin, of_apply]
    transfer +merge
    rfl
  have all := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => step i j
  eventually M =>
  intro _ p _ low z U hz hp h
  have he : (atFin U).submatrix rows cols = atFin ☆(U.submatrix rows cols) :=
    Matrix.ext fun i j => ‡all i j U
  rw [he, show (atFin ☆(U.submatrix rows cols)).det = _ from
    ‡(fin_det_star l) ☆(U.submatrix rows cols)]
  refine ‡(minor_cost hc b) low z _ hz hp ?_
  transfer +merge [h]
  exact h

/-- Convert the matrix of a filtered arrow in two adapted frames.
The inverse of the target frame has the same entries as in the determinant. -/
theorem atFin_arrow (d : Fin m → ℤ) (e : Fin n → ℤ) (C D : ℝ) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ (A : ★(Matrix (Fin m) (Fin m) ℂ)) (B : ★(Matrix (Fin n) (Fin n) ℂ))
        (f : ★(Matrix (Fin n) (Fin m) ℂ)),
        ☆(IsUnit A) → ☆(∀ i j, ‖A i j‖ ≤ C) → ☆(∀ i j, ‖A⁻¹ i j‖ ≤ C) →
        ☆(IsUnit B) → ☆(∀ i j, ‖B i j‖ ≤ D) → ☆(∀ i j, ‖B⁻¹ i j‖ ≤ D) →
        MaxEntry Limited (atFin f) → ☆(ShiftGE e d 0 (B⁻¹ * f * A)) →
        let U := atFin ☆(B⁻¹ * f * A)
        ShiftGE e d 0 U ∧ MaxEntry p U ∧
        ∃ (X : GL (Fin m) (★ℂ)) (Y : GL (Fin n) (★ℂ)),
          X.val = atFin A ∧ Y.val = atFin B ∧ Both p X ∧ Both p Y ∧
            atFin f * X.val = Y.val * U := by
  eventually M =>
  intro _ p _ low A B f ha ca ia hb cb ib cf shift U
  obtain ⟨X, hx, _, bx⟩ := ‡(atFin_frame m C) A ha ca ia
  obtain ⟨Y, hy, hy', by'⟩ := ‡(atFin_frame n D) B hb cb ib
  have eval : U = Y⁻¹.val * atFin f * X.val := by
    rw [hx, hy', ‡(atFin_mul n n m), ‡(atFin_mul n m m)]
    unfold U
    congr 1
    transfer +merge
    rfl
  refine ⟨‡(fin_shift_star e d) ☆(B⁻¹ * f * A) ?_, ?_, X, Y, hx, hy,
    bx.relax low, by'.relax low, ?_⟩
  · transfer +merge [shift]
    exact shift
  · rw [eval]
    exact ((by'.back.mul cf).mul bx.val).relax low
  · rw [eval, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end SectionConjecture.LogBound.SeedEstimates
