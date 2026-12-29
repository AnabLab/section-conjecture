import SectionConjecture.LogBound.PlaneAnchor.LimitFrame
import Mathlib.Analysis.Complex.Basic

/-!
# Limiting Hodge tests from the period blocks

This proves C2.11 of the plane anchor plan on issue #2721, as stated in issue #3391.
The waist and component blocks read the three tests without requiring an invertible full frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

namespace PlaneGrades

/-- Split a matrix reading along the three ordered coordinate blocks. -/
theorem mulVec_blocks {n I J K m : Type} [Fintype n] [Fintype I] [Fintype J]
    [Fintype K] (M : Matrix m n ℂ) (e : n ≃ I ⊕ (J ⊕ K)) (x : n → ℂ) :
    M *ᵥ x =
      M.submatrix id (fun i : I ↦ e.symm (.inl i)) *ᵥ (fun i ↦ x (e.symm (.inl i))) +
      M.submatrix id (fun j : J ↦ e.symm (.inr (.inl j))) *ᵥ
        (fun j ↦ x (e.symm (.inr (.inl j)))) +
      M.submatrix id (fun k : K ↦ e.symm (.inr (.inr k))) *ᵥ
        (fun k ↦ x (e.symm (.inr (.inr k)))) := by
  ext a
  simp only [mulVec, dotProduct, Pi.add_apply, submatrix_apply, id_eq]
  rw [← e.symm.sum_comp]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

/-- Extend vectors in the first two blocks by zero in the third block. -/
def extend {n I J K : Type} (e : n ≃ I ⊕ (J ⊕ K)) (x : I → ℂ) (y : J → ℂ) : n → ℂ :=
  fun a ↦ Sum.elim x (Sum.elim y (fun _ ↦ 0)) (e a)

/-- Extension by zero preserves step one when the first block has degree one. -/
theorem extend_mem {n I J K : Type} (e : n ≃ I ⊕ (J ⊕ K)) (d : n → ℤ)
    (di : ∀ i, d (e.symm (.inl i)) = 1) (x : I → ℂ) (y : J → ℂ)
    (hy : y ∈ std (fun j ↦ d (e.symm (.inr (.inl j)))) 1) :
    extend e x y ∈ std d 1 := by
  apply mem_std.mpr
  intro a ha
  obtain ⟨b, rfl⟩ := e.symm.surjective a
  rcases b with i | j | k
  · have h : (1 : ℤ) < 1 := by simpa only [di] using ha
    exact (lt_irrefl _ h).elim
  · simpa only [extend, Equiv.apply_symm_apply, Sum.elim_inr, Sum.elim_inl] using
      mem_std.mp hy j ha
  · simp only [extend, Equiv.apply_symm_apply, Sum.elim_inr]

end PlaneGrades

/-- Read the three grade tests in a triangular period matrix. R reads the
waists, B the component, and e orders the de Rham columns independently. -/
theorem plane_grades {n I J K : Type} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (A U : Matrix n n ℂ) (R : Matrix I n ℂ) (B : Matrix J n ℂ)
    (e : n ≃ I ⊕ (J ⊕ K)) (d : n → ℤ)
    (dk : ∀ k, d (e.symm (.inr (.inr k))) = 0)
    (di : ∀ i, d (e.symm (.inl i)) = 1)
    (hw : LinearMap.ker A.mulVecLin = LinearMap.ker R.mulVecLin)
    (hk : LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin = LinearMap.range A.mulVecLin)
    (hi : IsUnit ((R * U).submatrix id (fun i : I => e.symm (.inl i))))
    (hz : ∀ i j, (R * U) i (e.symm (.inr j)) = 0)
    (hj : IsUnit ((B * U).submatrix id (fun j : J => e.symm (.inr (.inl j))))) :
    let F := push U (std d)
    let V := (B * U).submatrix id (fun j : J => e.symm (.inr (.inl j)))
    let dJ := fun j : J => d (e.symm (.inr (.inl j)))
    LinearMap.range A.mulVecLin ⊓ F 1 = ⊥ ∧
    LinearMap.ker A.mulVecLin ⊔ F 1 = ⊤ ∧
    (LinearMap.ker A.mulVecLin ⊓ F 1).map B.mulVecLin = push V (std dJ) 1 := by
  classical
  dsimp only
  have hR (x : n → ℂ) : (R * U) *ᵥ x =
      (R * U).submatrix id (fun i : I ↦ e.symm (.inl i)) *ᵥ
        (fun i ↦ x (e.symm (.inl i))) := by
    have hzJ : (R * U).submatrix id (fun j : J ↦ e.symm (.inr (.inl j))) = 0 := by
      ext i j
      exact hz i (.inl j)
    have hzK : (R * U).submatrix id (fun k : K ↦ e.symm (.inr (.inr k))) = 0 := by
      ext i k
      exact hz i (.inr k)
    rw [PlaneGrades.mulVec_blocks _ e, hzJ, hzK, zero_mulVec, zero_mulVec, add_zero,
      add_zero]
  have hK {x : n → ℂ} (hx : x ∈ std d 1) :
      (fun k : K ↦ x (e.symm (.inr (.inr k)))) = 0 := by
    funext k
    exact mem_std.mp hx _ (by rw [dk]; decide)
  have hI {x : n → ℂ} (hx : R *ᵥ (U *ᵥ x) = 0) :
      (fun i : I ↦ x (e.symm (.inl i))) = 0 := by
    apply mulVec_injective_of_isUnit hi
    rw [mulVec_zero, ← hR, ← mulVec_mulVec]
    exact hx
  have hB {x : n → ℂ} (hx : x ∈ std d 1)
      (hxi : (fun i : I ↦ x (e.symm (.inl i))) = 0) :
      (B * U) *ᵥ x =
        (B * U).submatrix id (fun j : J ↦ e.symm (.inr (.inl j))) *ᵥ
          (fun j ↦ x (e.symm (.inr (.inl j)))) := by
    rw [PlaneGrades.mulVec_blocks _ e, hxi, hK hx, mulVec_zero, mulVec_zero, zero_add,
      add_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply bot_unique
    rintro z ⟨hzA, x, hx, rfl⟩
    rw [← hk, hw] at hzA
    have hxi := hI hzA.1
    have hxj : (fun j : J ↦ x (e.symm (.inr (.inl j)))) = 0 := by
      apply mulVec_injective_of_isUnit hj
      rw [mulVec_zero, ← hB hx hxi, ← mulVec_mulVec]
      exact hzA.2
    have hx0 : x = 0 := by
      funext a
      obtain ⟨b, rfl⟩ := e.symm.surjective a
      rcases b with i | j | k
      · exact congrFun hxi i
      · exact congrFun hxj j
      · exact congrFun (hK hx) k
    simpa only [hx0, map_zero] using (Submodule.zero_mem (⊥ : Submodule ℂ (n → ℂ)))
  · apply top_unique
    intro z _
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr hi (R *ᵥ z)
    let v := PlaneGrades.extend e x (0 : J → ℂ)
    have hv : v ∈ std d 1 := PlaneGrades.extend_mem e d di x 0 (Submodule.zero_mem _)
    have hRv : R *ᵥ (U *ᵥ v) = R *ᵥ z := by
      rw [mulVec_mulVec, hR]
      simpa only [v, PlaneGrades.extend, Equiv.apply_symm_apply, Sum.elim_inl] using hx
    apply Submodule.mem_sup.mpr
    refine ⟨z - U *ᵥ v, ?_, U *ᵥ v, ⟨v, hv, rfl⟩, sub_add_cancel _ _⟩
    rw [hw]
    change R *ᵥ (z - U *ᵥ v) = 0
    rw [mulVec_sub, hRv, sub_self]
  · apply le_antisymm
    · rintro z ⟨w, ⟨hwA, x, hx, rfl⟩, rfl⟩
      rw [hw] at hwA
      have hxi := hI hwA
      refine ⟨fun j ↦ x (e.symm (.inr (.inl j))), mem_std.mpr ?_, ?_⟩
      · intro j hjd
        exact mem_std.mp hx _ hjd
      · exact (hB hx hxi).symm.trans (mulVec_mulVec _ _ _).symm
    · rintro z ⟨y, hy, rfl⟩
      let x := PlaneGrades.extend e (0 : I → ℂ) y
      have hx : x ∈ std d 1 := PlaneGrades.extend_mem e d di 0 y hy
      have hxi : (fun i : I ↦ x (e.symm (.inl i))) = 0 := by
        simp only [x, PlaneGrades.extend, Equiv.apply_symm_apply, Sum.elim_inl]
      refine ⟨U *ᵥ x, ⟨?_, x, hx, rfl⟩, ?_⟩
      · rw [hw]
        change R *ᵥ (U *ᵥ x) = 0
        rw [mulVec_mulVec, hR, hxi, mulVec_zero]
      · change B *ᵥ (U *ᵥ x) = _
        rw [mulVec_mulVec, hB hx hxi]
        simp only [x, PlaneGrades.extend, Equiv.apply_symm_apply, Sum.elim_inr,
          Sum.elim_inl, mulVecLin_apply]

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
