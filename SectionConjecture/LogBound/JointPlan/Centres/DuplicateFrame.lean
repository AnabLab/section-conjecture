import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedTransport

/-!
# Matching one copy to the other in a pair of finite flags

Before imposing any output condition, insert into the second block a
linear reading of the first one. If the reading respects the flags then
the same column degrees still display every step. The two coordinate
subsets of an adapted pair of bases now display the corresponding graph.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Matrix
open scoped Alphabet

variable (Z : Systems) (M : BlockFrame Z.moving.α) (A : BlockFrame (LongScalar Z))
    (D : Matrix (LongScalar Z) Z.moving.α ℂ)

local notation "L" => ListIndex (Systems.shape Z)
local notation "e" => listOrder Z

def duplicateShift : Matrix L L ℂ :=
  reindex e e (fromBlocks 1 0 D 1)

theorem duplicateShift_unit : IsUnit (duplicateShift Z D) := by
  unfold duplicateShift
  apply (isUnit_submatrix_equiv (e).symm (e).symm).mpr
  apply (Matrix.isUnit_iff_isUnit_det (fromBlocks 1 0 D 1)).mpr
  rw [det_fromBlocks_zero₁₂]
  simp

theorem duplicateShift_inv : (duplicateShift Z D)⁻¹ = duplicateShift Z (-D) := by
  rw [duplicateShift, inv_reindex, inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _
    (iff_of_true isUnit_one isUnit_one)]
  simp [duplicateShift]

theorem duplicateShift_apply (u : Z.moving.α → ℂ) (v : LongScalar Z → ℂ) :
    duplicateShift Z D *ᵥ (Sum.elim u v ∘ (e).symm) =
      Sum.elim u (D *ᵥ u + v) ∘ (e).symm := by
  have hv : (Sum.elim u v ∘ (e).symm) ∘ e = Sum.elim u v := by funext i; simp
  rw [duplicateShift, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, hv,
    fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, add_zero] <;> rfl

/-- The input degrees are unchanged. -/
def duplicateFrame : FlagMatrix Z.shape where
  degree := (blockMatrix Z M A).degree
  mat := duplicateShift Z D * (blockMatrix Z M A).mat
  unit := (duplicateShift_unit Z D).mul (blockMatrix Z M A).unit

theorem duplicateFrame_apply (x : L → ℂ) :
    (duplicateFrame Z M A D).mat *ᵥ x =
      let u := M.mat *ᵥ (x ∘ e ∘ Sum.inl)
      let v := A.mat *ᵥ (x ∘ e ∘ Sum.inr)
      Sum.elim u (D *ᵥ u + v) ∘ (e).symm := by
  change (duplicateShift Z D * reindex e e (fromBlocks M.mat 0 0 A.mat)) *ᵥ x = _
  rw [← mulVec_mulVec, reindex_apply,
    submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec,
    zero_mulVec, zero_mulVec, add_zero, zero_add]
  exact duplicateShift_apply Z D _ _

private theorem duplicateShift_preserves
    (hD : ∀ k u, u ∈ M.tape k → D *ᵥ u ∈ A.tape k) (k : ℤ) (x : L → ℂ) :
    x ∈ (blockMatrix Z M A).tape k →
      duplicateShift Z D *ᵥ x ∈ (blockMatrix Z M A).tape k := by
  obtain ⟨u, v, rfl⟩ : ∃ (u : Z.moving.α → ℂ) (v : LongScalar Z → ℂ),
      x = Sum.elim u v ∘ (e).symm := by
    refine ⟨x ∘ e ∘ Sum.inl, x ∘ e ∘ Sum.inr, ?_⟩
    funext i
    obtain ⟨i, rfl⟩ := (e).surjective i
    cases i <;> simp
  rw [duplicateShift_apply, FlagMatrix.mem_iff, blockMatrix_passes, FlagMatrix.mem_iff,
    blockMatrix_passes]
  exact fun h => ⟨h.1, (A.tape k).add_mem (hD k u h.1) h.2⟩

theorem duplicateFrame_tape (hD : ∀ k u, u ∈ M.tape k → D *ᵥ u ∈ A.tape k) :
    (duplicateFrame Z M A D).tape = (blockMatrix Z M A).tape := by
  change push (duplicateShift Z D * (blockMatrix Z M A).mat) (std (blockMatrix Z M A).degree) = _
  rw [push_mul]
  funext k
  ext x
  change (∃ y, y ∈ (blockMatrix Z M A).tape k ∧ duplicateShift Z D *ᵥ y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact duplicateShift_preserves Z M A D hD k y hy
  · intro hx
    refine ⟨(duplicateShift Z D)⁻¹ *ᵥ x, ?_, ?_⟩
    · rw [duplicateShift_inv]
      refine duplicateShift_preserves Z M A (-D) ?_ k x hx
      intro l y hy
      rw [neg_mulVec]
      exact (A.tape l).neg_mem (hD l y hy)
    · rw [mulVec_mulVec, mul_nonsing_inv _ ((duplicateShift Z D).isUnit_iff_isUnit_det.mp
        (duplicateShift_unit Z D)), one_mulVec]

theorem duplicateFrame_adapted {U : Set (Z.moving.α → ℂ)} {V : Set (LongScalar Z → ℂ)}
    {T : Set (L → ℂ)} (mu : Adapted M.mat U) (av : Adapted A.mat V)
    (test : ∀ u v, Sum.elim u (D *ᵥ u + v) ∘ (e).symm ∈ T ↔ u ∈ U ∧ v ∈ V) :
    Adapted (duplicateFrame Z M A D).mat T := by
  obtain ⟨I, hI⟩ := mu
  obtain ⟨J, hJ⟩ := av
  refine ⟨{i | Sum.elim (· ∈ I) (· ∈ J) ((e).symm i)}, fun x => ?_⟩
  rw [duplicateFrame_apply]
  change Sum.elim (M.mat *ᵥ (x ∘ e ∘ Sum.inl))
    (D *ᵥ (M.mat *ᵥ (x ∘ e ∘ Sum.inl)) + A.mat *ᵥ (x ∘ e ∘ Sum.inr)) ∘ (e).symm ∈ T ↔ _
  rw [test, hI, hJ]
  constructor
  · rintro ⟨h, g⟩ l
    obtain ⟨l, rfl⟩ := (e).surjective l
    cases l with
    | inl i => simpa using h i
    | inr j => simpa using g j
  · intro h
    constructor
    · intro i hi
      exact h (e (.inl i)) (by simpa using hi)
    · intro j hj
      exact h (e (.inr j)) (by simpa using hj)

private theorem shift_entry {C : ℝ} (hC : 1 ≤ C) (hb : ∀ i j, ‖D i j‖ ≤ C) (i j : L) :
    ‖duplicateShift Z D i j‖ ≤ C := by
  have h0 := zero_le_one.trans hC
  change ‖fromBlocks 1 0 D 1 ((e).symm i) ((e).symm j)‖ ≤ C
  cases (e).symm i <;> cases (e).symm j
  · simp only [fromBlocks_apply₁₁, Matrix.one_apply]
    split_ifs <;> simp [hC, h0]
  · simpa using h0
  · exact hb _ _
  · simp only [fromBlocks_apply₂₂, Matrix.one_apply]
    split_ifs <;> simp [hC, h0]

theorem duplicateFrame_cost {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C) (hm : M.Bounded B)
    (ha : A.Bounded B) (hb : ∀ i j, ‖D i j‖ ≤ C) :
    (duplicateFrame Z M A D).cost ≤ Fintype.card L * (C * B) := by
  have b := (FlagMatrix.cost_le_iff _ _).mp (blockMatrix_cost Z M A hB hm ha)
  apply (FlagMatrix.cost_le_iff _ _).mpr
  intro i j
  refine ⟨transport_entry_mul_le (shift_entry Z D hC hb) (fun l k => (b l k).1) i j, ?_⟩
  change ‖(duplicateShift Z D * (blockMatrix Z M A).mat)⁻¹ i j‖ ≤ _
  rw [Matrix.mul_inv_rev, duplicateShift_inv, mul_comm C B]
  exact transport_entry_mul_le (fun l k => (b l k).2)
    (shift_entry Z (-D) hC (fun l k => by simpa using hb l k)) i j

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
