import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import SectionConjecture.PartI.GenericRank
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# The first nonzero coefficient of a graded minor

For M3 use the matrix of the image over the ring of formal series.
A single column basis is fixed over its fraction field. For each
step choose the first coefficient nonzero on some row selection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R : Type} [CommRing R] [IsDomain R]

/-- The generic rank calculation for the incoming algebraic frame. -/
theorem generic_rank (f : Matrix (Fin n) (Fin m) R)
    (P : Matrix (Fin m) (Fin m) R⟦X⟧)
    (hf : (f.map (algebraMap R (FractionRing R))).rank = n)
    (hP : (P.map constantCoeff).det ≠ 0) :
    ((f.map C * P).map (algebraMap R⟦X⟧ (FractionRing R⟦X⟧))).rank = n := by
  let ι := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hdet : (P.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero_iff ι hi]
    intro h
    exact hP (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero])
  change ((f.map C * P).map ι).rank = n
  rw [Matrix.map_mul, rank_mul_eq_left_of_det_ne_zero _ _ hdet]
  have ht := PartI.rank_map_le_rank_map f (ι.comp C) (hi.comp C_injective)
    (algebraMap R (FractionRing R))
  rw [hf] at ht
  exact le_antisymm (by simpa using ((f.map C).map ι).rank_le_card_height) ht

/-- A nonzero minor on any subfamily of the columns of a basis. -/
theorem rows_of_basis {A : Matrix (Fin n) (Fin n) R⟦X⟧} (ha : A.det ≠ 0)
    {J : Type} [Fintype J] [DecidableEq J] (s : J → Fin n) (hs : Function.Injective s) :
    ∃ ρ : J → Fin n, (A.submatrix ρ s).det ≠ 0 := by
  let ι := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
  let B := A.map ι
  have hB : B.det ≠ 0 := by
    rw [show B = A.map ι from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr ha
  let D := B.submatrix id s
  have hc : LinearIndependent (FractionRing R⟦X⟧) D.col :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hB).comp _ hs
  have hr : D.rank = Fintype.card J :=
    D.rank_eq_finrank_span_cols.trans (linearIndependent_iff_card_eq_finrank_span.mp hc).symm
  obtain ⟨ρ,hρ⟩ := D.exists_independent_rows hr.ge
  have hne : ((A.submatrix ρ s).map ι).det ≠ 0 :=
    (D.det_submatrix_ne_zero_iff hr ρ id).mpr ⟨hρ,hc⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hne
  exact ⟨ρ,fun h => hne (by rw [h, map_zero])⟩

/-- The least order over all row selections, including repetitions. -/
theorem first_rows {A : Matrix (Fin n) (Fin n) R⟦X⟧} (ha : A.det ≠ 0)
    {J : Type} [Fintype J] [DecidableEq J] (s : J → Fin n) (hs : Function.Injective s) :
    ∃ (a : ℕ) (ρ : J → Fin n), coeff a (A.submatrix ρ s).det ≠ 0 ∧
      ∀ τ : J → Fin n, ∀ k < a, coeff k (A.submatrix τ s).det = 0 := by
  classical
  obtain ⟨ρ,hρ⟩ := rows_of_basis ha s hs
  obtain ⟨k,hk⟩ := exists_coeff_ne_zero_iff_ne_zero.mpr hρ
  have h : ∃ k : ℕ, ∃ τ : J → Fin n, coeff k (A.submatrix τ s).det ≠ 0 := ⟨k,ρ,hk⟩
  obtain ⟨σ,hσ⟩ := Nat.find_spec h
  exact ⟨Nat.find h, σ, hσ, fun τ l hl => Classical.byContradiction fun hne =>
    Nat.find_min h hl ⟨τ,hne⟩⟩

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
