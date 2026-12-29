import SectionConjecture.LogBound.SeedEstimates.CoordinateGoals
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Reindexing
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Framed

/-!
# Reindexing the image step of a geometric tree

For the spread in `trperiod.tex`, lines 1145–1155, the incoming and outgoing frames
may have different finite index types. The image calculation in the chosen numberings
recovers the flag on the original indices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation CircleSeed.GeometricTree

variable {R I I' J J' : Type} [Field R] [Fintype I] [Fintype I'] [Fintype J] [Fintype J']

/-- Returning a numbered frame to its original coordinates recovers the original flag. -/
theorem framed_coordinates (i : I' ≃ I) (P : Matrix I I R) (d : I → ℤ) :
    (framed (P.submatrix i i) (d ∘ i)).map (basisMap R i) = framed P d := by
  have h : ReindexesFlags i.symm (framed P d) (framed (P.submatrix i i) (d ∘ i)) :=
    (spells_std i.symm d).push P
  ext p v
  rw [ModuleFlag.mem_map, h p v]
  simp only [basisMap_mulVec_equiv, Equiv.symm_symm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [Function.comp_assoc] using hw
  · exact fun hv => ⟨_, hv, by ext; simp⟩

/-- The image identity can be checked in any numberings of its source and target. -/
theorem map_framed_iff_submatrix (i : I' ≃ I) (j : J' ≃ J)
    (f : Matrix J I R) (P : Matrix I I R) (Q : Matrix J J R) (d : I → ℤ) (e : J → ℤ) :
    (framed P d).map f = framed Q e ↔
      (framed (P.submatrix i i) (d ∘ i)).map (f.submatrix j i) =
        framed (Q.submatrix j j) (e ∘ j) := by
  classical
  rw [← framed_coordinates i P d, ← framed_coordinates j Q e, coordinates_map i j]
  have inv : Function.LeftInverse (ModuleFlag.map (basisMap R j.symm))
      (ModuleFlag.map (basisMap R j)) := by
    intro F
    rw [← ModuleFlag.map_mul_mat, basisMap_symm_mul, ModuleFlag.map_one_mat]
  exact inv.injective.eq_iff

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
