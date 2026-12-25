import SectionConjecture.LogBound.ArcGates.Rescale
import SectionConjecture.LogBound.ScalarGates.Spectral
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.FrameConstruction

/-!
# The additive gate in openai/math's conventions

Bridge item (4) for the arc gates (`#542`, R5), continued. openai/math's
`FourierFrames.transitionMatrix` orders the ports as `(mode, label)` and is built from
`truncatedMul` (`conv`), `translateJet` (`shiftMatrix ⊗ 1`) and `characterMatrix`.
`ScalarGates` orders them as `(label, mode)` and uses `jetMat`, `recentre` and helper-2's
`charMatrix`. This file matches the two.

* `jetMat_reindex`: `jetMat` is `conv` after swapping the two port factors.
* `recentre_one_eq_shiftMatrix`, `kron_recentre_reindex`: the translation by `x`.
* `taylorGate_reindex`: over `ℂ`, the additive gate `taylorGate D Φ Ψ x 1` is
  `truncatedMul D Φ * translateJet Λ D x * truncatedMul D Ψ`.
* `charMatrix_map_ringHom`: a ring homomorphism that sends the coefficients through
  `σ : F →+* ℂ` sends helper-2's `charMatrix ζ` to openai/math's `characterMatrix (σ ζ)`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarGates

open scoped Kronecker
open OAI.NumberTheory.Transcendence (jetMat jetMat_apply)
open OAI.NumberTheory.Transcendence.MumfordTate.L (conv shiftMatrix)
open OAI.LinearAlgebra.Matrix (truncatedMul translateJet)

section Ring

variable {R : Type} [CommRing R] {Λ : Type}

/-- `jetMat` is openai/math's `conv` with the port factors swapped. -/
theorem jetMat_reindex (D : ℕ) (F : Matrix Λ Λ (PowerSeries R)) :
    (jetMat D F).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      conv D D F := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [jetMat_apply, conv]

/-- The re-expansion with `s = 1` is the Taylor translation. -/
theorem recentre_one_eq_shiftMatrix (D : ℕ) (x : R) : recentre D x 1 = shiftMatrix D D x := by
  ext i j
  rw [recentre_apply, shiftMatrix, Matrix.of_apply, one_pow, mul_one]

/-- The translation on the jets of every label, with the port factors swapped. -/
theorem kron_recentre_reindex [DecidableEq Λ] (D : ℕ) (x : R) :
    ((1 : Matrix Λ Λ R) ⊗ₖ recentre D x 1).reindex (Equiv.prodComm Λ (Fin D))
        (Equiv.prodComm Λ (Fin D)) = shiftMatrix D D x ⊗ₖ (1 : Matrix Λ Λ R) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [recentre_one_eq_shiftMatrix, mul_comm]

end Ring

section Complex

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Over `ℂ`, the additive Taylor gate is openai/math's composite of truncated
multiplications and the Taylor translation. -/
theorem taylorGate_reindex (D : ℕ) (Φ Ψ : Matrix Λ Λ (PowerSeries ℂ)) (x : ℂ) :
    (taylorGate D Φ Ψ x 1).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      truncatedMul D Φ * translateJet Λ D x * truncatedMul D Ψ := by
  rw [taylorGate, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm Λ (Fin D)).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm Λ (Fin D)).symm]
  simp only [← Matrix.reindex_apply, jetMat_reindex, kron_recentre_reindex, translateJet]

end Complex

section Characters

variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {J m : Type} [Fintype J] [DecidableEq J]
  [DecidableEq m]

/-- A ring homomorphism compatible with `σ : F →+* ℂ` on the coefficients sends helper-2's
character matrix to openai/math's. -/
theorem charMatrix_map_ringHom {A B : Type*} [CommSemiring A] [Algebra F A] [CommSemiring B]
    [Algebra ℂ B] (g : A →+* B) (σ : F →+* ℂ)
    (hg : ∀ x, g (algebraMap F A x) = algebraMap ℂ B (σ x)) (ζ : F)
    (P : (J → ZMod N) → Equiv.Perm m) (v : J → A) :
    (charMatrix ζ P v).map g =
      OAI.Analysis.Fourier.characterMatrix (σ ζ) P (fun k => g (v k)) := by
  rw [charMatrix, OAI.Analysis.Fourier.characterMatrix]
  ext x y
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_prod, map_pow, hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_projector σ P j]
  rfl

end Characters

end SectionConjecture.LogBound.ScalarGates
