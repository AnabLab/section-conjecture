import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# An integral left inverse using a square subfamily

Lemma 23.3, the unit minor in (23.6) (`eq:hermiterec`). A finite
matrix which detects all nonzero columns over the residue field
recovers every linear functional using only a square list of rows.
-/

open Matrix Module

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {I J K R : Type} [Finite I] [Fintype J] [DecidableEq J] [Field K]


/-- Select as many independent rows as there are columns. -/
theorem minor (A : Matrix I J K) (h : ∀ v : J → K, A *ᵥ v = 0 → v = 0) :
    ∃ e : J → I, IsUnit (A.submatrix e id) := by
  classical
  have hi : Function.Injective A.mulVecLin := by
    intro v w he
    exact sub_eq_zero.mp (h (v - w) (by rw [← mulVecLin_apply, map_sub, he, sub_self]))
  obtain ⟨ι, a, ha, hs, hl⟩ := exists_linearIndependent' K A.row
  let _ : Finite ι := Finite.of_injective a ha
  let _ := Fintype.ofFinite ι
  have hc : Fintype.card J = Fintype.card ι := by
    rw [← finrank_span_eq_card hl, hs, ← A.rank_eq_finrank_span_row,
      Matrix.rank, LinearMap.finrank_range_of_inj hi, Module.finrank_pi]
  let e := Fintype.equivOfCardEq hc
  exact ⟨a ∘ e, linearIndependent_rows_iff_isUnit.mp (hl.comp e e.injective)⟩

variable [CommRing R] [IsLocalRing R]

/-- The selected square matrix has an inverse over the original
local ring, so recovering a row introduces no denominators. -/
theorem recover (A : Matrix I J R)
    (h : ∀ v : J → IsLocalRing.ResidueField R, A.map (IsLocalRing.residue R) *ᵥ v = 0 → v = 0) :
    ∃ e : J → I, ∀ l : J → R, ∃ c : J → R, c ᵥ* (A.submatrix e id) = l := by
  obtain ⟨e, he⟩ := minor _ h
  let B := A.submatrix e id
  have hb : IsUnit B.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp he).ne_zero
  refine ⟨e, fun l => ⟨l ᵥ* B⁻¹, ?_⟩⟩
  change (l ᵥ* B⁻¹) ᵥ* B = l
  rw [vecMul_vecMul, Matrix.nonsing_inv_mul B hb, vecMul_one]

end
end SectionConjecture.LogBound.UnitGrid
