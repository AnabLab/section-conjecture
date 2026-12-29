import SectionConjecture.LogBound.SeedEstimates.GradedPivot
import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Degree shifts in a numbered pair of frames

An ordinary filtered map has degree shift at least zero in the adapted
frames. The vanishing entries transfer simultaneously on their fixed finite
numberings, including when one of the index sets is empty.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds
open FlagInterpolation

variable {m n : ℕ}

/-- Recover the standard degree condition from the original flags. -/
theorem shiftGE_of_numbered_maps {I J : Type} [Fintype I] [Fintype J]
    (i : Fin m ≃ I) (j : Fin n ≃ J) {d : Fin m → ℤ} {e : Fin n → ℤ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} {g : Matrix J I ℂ}
    (hA : IsUnit A) (hB : IsUnit B)
    (h : Maps (push (basisMap ℂ i) (push A (std d))) (push (basisMap ℂ j) (push B (std e))) g) :
    ShiftGE e d 0 (B⁻¹ * g.submatrix j i * A) := by
  have ha : Shows (push A (std d)) d A := ⟨hA, rfl⟩
  have hb : Shows (push B (std e)) e B := ⟨hB, rfl⟩
  apply (ha.maps_iff hb).mp
  rw [← push_le, ← push_mul] at h
  have h' := (push_gc (basisMap ℂ j.symm)).monotone_l h
  rw [← push_mul, ← push_mul _ (basisMap ℂ j), basisMap_symm_mul, push_one,
    mul_basisMap, basisMap_mul] at h'
  exact push_le.mp h'

private theorem entry_shift_star (e : Fin n → ℤ) (d : Fin m → ℤ) (i : Fin n) (j : Fin m) :
    ∀ᵂ M, ∀ (A : ★(Matrix (Fin n) (Fin m) ℂ)), ☆(ShiftGE e d 0 A) →
      e i - d j < 0 → ☆(A i j) = 0 := by
  by_cases hlt : e i - d j < 0
  · eventually M =>
    intro A h _
    transfer [h]
    exact h (i := i) (j := j) hlt
  · exact Filter.Eventually.of_forall fun _ _ _ _ he => absurd he hlt

/-- The ordinary matrix of internal entries obeys the original degree inequalities. -/
theorem fin_shift_star (e : Fin n → ℤ) (d : Fin m → ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin n) (Fin m) ℂ)), ☆(ShiftGE e d 0 A) →
      ShiftGE e d 0 (Matrix.of fun i j => ☆(A i j)) := by
  have h := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    entry_shift_star e d i j
  eventually M =>
  intro _ A hA i j hij
  exact ‡h i j A hA hij

end SectionConjecture.LogBound.SeedEstimates
