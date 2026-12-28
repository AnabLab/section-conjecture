import SectionConjecture.LogBound.SeedEstimates.CentralRead
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# The forgotten part of the rational read

A preimage does not change the zero fibre. At an image the increase
in its dimension is the drop in the dimension of the output step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.RationalRead

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Module

variable {W Z I J : Type} [Fintype W] [Fintype Z] [Fintype I] [Fintype J]
    {a : RationalRead W I} {A : ModuleFlag ℂ W} {T : ModuleFlag ℂ I}

/-- Inputs in the indicated step satisfying the test and reading zero. -/
def nullStep (a : RationalRead W I) (A : ModuleFlag ℂ W) (r : ℤ) :
    Submodule ℂ (W → ℂ) :=
  (A r ⊓ (a.test.map (algebraMap ℚ ℂ)).mulVecLin.ker) ⊓
    (a.out.map (algebraMap ℚ ℂ)).mulVecLin.ker

theorem mem_nullStep (r : ℤ) (x : W → ℂ) :
    x ∈ a.nullStep A r ↔ x ∈ A r ∧ a.Reads x 0 :=
  and_assoc

theorem null_start [DecidableEq W] (A : ModuleFlag ℂ W) (r : ℤ) :
    (start W).nullStep A r = ⊥ := by
  ext x
  simp only [mem_nullStep, reads_start, Submodule.mem_bot]
  exact ⟨And.right, fun h => ⟨h.symm ▸ (A r).zero_mem, h⟩⟩

theorem null_before [DecidableEq I] [DecidableEq J] (a : RationalRead W I)
    (f : Matrix I J ℚ) (g : Matrix J I ℚ) (hg : g * f = 1)
    (A : ModuleFlag ℂ W) (r : ℤ) :
    (a.before f g).nullStep A r = a.nullStep A r := by
  ext x
  rw [mem_nullStep, mem_nullStep, reads_before _ _ _ hg, mulVec_zero]

theorem null_join (a : RationalRead W I) (b : RationalRead Z J)
    (A : ModuleFlag ℂ W) (B : ModuleFlag ℂ Z) (r : ℤ) :
    finrank ℂ ((a.join b).nullStep (A.plus B) r) =
      finrank ℂ (a.nullStep A r) + finrank ℂ (b.nullStep B r) := by
  have eq : (a.join b).nullStep (A.plus B) r =
      ((a.nullStep A r).prod (b.nullStep B r)).comap
        (vecSumEquiv W Z ℂ).symm.toLinearMap := by
    ext x
    rw [mem_nullStep, ModuleFlag.mem_plus, reads_join]
    change _ ↔ (x ∘ Sum.inl) ∈ a.nullStep A r ∧ (x ∘ Sum.inr) ∈ b.nullStep B r
    rw [mem_nullStep, mem_nullStep]
    exact and_and_and_comm
  rw [eq, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- Rank-nullity for the output restricted to the admissible input step. -/
theorem Carries.dim_null (h : a.Carries A T) (r : ℤ) :
    finrank ℂ (T r) + finrank ℂ (a.nullStep A r) =
      finrank ℂ ↥(A r ⊓ (a.test.map (algebraMap ℚ ℂ)).mulVecLin.ker) := by
  let U := A r ⊓ (a.test.map (algebraMap ℚ ℂ)).mulVecLin.ker
  let f := (a.out.map (algebraMap ℚ ℂ)).mulVecLin
  have eq : T r = U.map f := by
    ext y
    rw [h r]
    exact ⟨fun ⟨x, hx, test, out⟩ => ⟨x, ⟨hx, test⟩, out⟩,
      fun ⟨x, ⟨hx, test⟩, out⟩ => ⟨x, hx, test, out⟩⟩
  rw [eq]
  exact f.finrank_map_add_finrank_inf_ker U

theorem dim_after (f : Matrix J I ℚ) {U : ModuleFlag ℂ J}
    (h : a.Carries A T) (hf : (a.after f).Carries A U) (r : ℤ) :
    finrank ℂ (U r) + finrank ℂ ((a.after f).nullStep A r) =
      finrank ℂ (T r) + finrank ℂ (a.nullStep A r) :=
  (hf.dim_null r).trans (h.dim_null r).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.RationalRead
