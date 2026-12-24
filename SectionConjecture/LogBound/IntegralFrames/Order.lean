import SectionConjecture.LogBound.LocalFourier.Frame
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition

/-!
# Read pinned Taylor matrices in label order

Lemma 21.5 (`lem:fixD`). Reindex without a basis change.
Use the additive coefficient matrices in the pinned gate
throughout, including for the translation of the jet.
-/

namespace SectionConjecture.LogBound.IntegralFrames

noncomputable section

open OAI.NumberTheory.Transcendence MumfordTate.L PadicSchanuel
open OAI.LinearAlgebra.Matrix (truncatedMul translateJet)
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open LocalTaylor LocalFourier Matrix PowerSeries
open scoped Kronecker

variable {L : Type} {n : ℕ}

/-- Put the label first, the Taylor slot second. -/
def reorder (A : Matrix (Fin n × L) (Fin n × L) ℂ) : Matrix (L × Fin n) (L × Fin n) ℂ :=
  A.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

/-- Composition is unchanged by this fixed permutation. -/
theorem reorder_mul [Fintype L] (A B : Matrix (Fin n × L) (Fin n × L) ℂ) :
    reorder (A * B) = reorder A * reorder B :=
  (submatrix_mul_equiv A B (Equiv.prodComm _ _) (Equiv.prodComm _ _)
    (Equiv.prodComm _ _)).symm

/-- Truncated multiplication is the unnormalized Taylor block. -/
theorem truncated (n : ℕ) (F : Matrix L L ℂ⟦X⟧) :
    reorder (truncatedMul n F) = jet n (fun k => atDegree k F) := by
  ext i j
  rfl

/-- The translation block acts only on the modes. -/
theorem translated [DecidableEq L] (n : ℕ) (x : ℂ) :
    reorder (translateJet L n x) = (1 : Matrix L L ℂ) ⊗ₖ shiftMatrix n n x := by
  ext i j
  exact mul_comm _ _

/-- Integral at a unit displacement or any smaller displacement. -/
theorem shift_bound [UltrametricAbsoluteValue ℂ] (n : ℕ) {x : ℂ} (hx : ν x ≤ 1) :
    EntrywiseNormBound (shiftMatrix n n x) 1 := by
  refine ⟨zero_le_one, fun i j => ?_⟩
  rw [shiftMatrix, of_apply, map_mul, map_pow]
  exact (mul_le_of_le_one_right (ν.nonneg _) (pow_le_one₀ (ν.nonneg _) hx)).trans
    (ultrametric.apply_natCast_le_one (by simp) (map_one ν))

end
end SectionConjecture.LogBound.IntegralFrames
