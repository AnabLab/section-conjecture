import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Determinant

/-!
# Determinants and flags on a fixed finite numbering

The entries of a transferred graded minor have ordinary indices in `Fin n`.
To apply `asMat_det` we identify them with the entries in the internal numbering.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open Matrix
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation (push std)

variable {n : ℕ}

/-- The matrix in the internal numbering of `Fin n`. -/
def numberedMatrix [M : World] [Arith M] [IndexWorld M]
    (A : ★(Matrix (Fin n) (Fin n) ℂ)) : iMat ℂ (Fin n) (Fin n) :=
  ✧(Matrix.of fun i j => natEntries (m := n) (fun B _ => B) A 0 (Fin.val i) (Fin.val j))

private theorem numberedMatrix_entry (i j : Fin n) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin n) (Fin n) ℂ)),
      asMat ℂ (Fin n) (Fin n) (numberedMatrix A) i j = ☆(A i j) := by
  eventually M =>
  intro _ A
  have hn := ‡(natCast_star n)
  have hi := ‡(natCast_star i.val)
  have hj := ‡(natCast_star j.val)
  have ti := toIx_fin i
  have tj := toIx_fin j
  unfold Ix.value at ti tj
  rw [asMat_apply]
  unfold numberedMatrix
  lin_transfer [hn, hi, hj, ti, tj]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  simp [natEntries]
  rename_i hi' hj'
  exact congrArg₂ A (Fin.ext hi') (Fin.ext hj')

/-- Externalizing the numbered matrix gives the actual entries at all ordinary indices. -/
theorem asMat_numbered (n : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin n) (Fin n) ℂ)),
      asMat ℂ (Fin n) (Fin n) (numberedMatrix A) =
        Matrix.of fun i j : Fin n => ☆(A i j) :=
  (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    numberedMatrix_entry (n := n) i j).mono fun _ H _ _ A =>
      Matrix.ext fun i j => H i j A

/-- The determinant of the actual entries at ordinary indices is the transferred
determinant, including the empty minor. -/
theorem fin_det_star (n : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin n) (Fin n) ℂ)),
      (Matrix.of fun i j : Fin n => ☆(A i j)).det = ☆A.det := by
  eventually M =>
  intro _ A
  rw [← ‡(asMat_numbered n) A, ‡(asMat_det ℂ)]
  have hn := ‡(natCast_star n)
  unfold numberedMatrix
  lin_transfer [hn]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  rw [of_natEntries]

/-- The numbered internal frame gives the moving flag of the same ordinary columns
with their original degrees, simultaneously for all internal matrices. -/
theorem fin_flag_star (d : Fin n → ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] (A : ★(Matrix (Fin n) (Fin n) ℂ)),
      asFlt ℂ (Fin n) ✧(push
        (Matrix.of fun i j : Fin ⬡(↑n : ★ℕ) =>
          natEntries (m := n) (fun B _ => B) A 0 (Fin.val i) (Fin.val j))
        (std fun i => natDegrees d (Fin.val i))) =
      push (Matrix.of fun i j : Fin n => ☆(A i j)) (std d) := by
  eventually M =>
  intro _ A
  have hdeg₀ := ‡(natDegrees_asVec d)
  have hdeg := @hdeg₀ _
  rw [← ‡(asMat_numbered n) A, ‡(asFlt_std ℂ) (Fin n) d _ hdeg, ‡(asFlt_push ℂ)]
  congr 1
  unfold numberedMatrix
  lin_transfer
  rfl

end SectionConjecture.LogBound.SeedEstimates
