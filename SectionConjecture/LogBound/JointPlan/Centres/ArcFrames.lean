import SectionConjecture.LogBound.JointPlan.Centres.MovingAdapted
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-!
# The arc needs no scalar conversion estimate

Only the forgotten kernel is adapted on this side. Its scalar part is
zero, so one may choose an orthonormal basis for the entire scalar tape,
independently of the moving basis. The triangular output adjustment at
the common centre is unnecessary here.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Matrix
open scoped Alphabet

theorem blockMatrix_tape_eq (Z : Systems) {M M' : BlockFrame Z.moving.α}
    {A A' : BlockFrame (LongScalar Z)} (hm : M.tape = M'.tape) (ha : A.tape = A'.tape) :
    (blockMatrix Z M A).tape = (blockMatrix Z M' A').tape := by
  funext k
  ext v
  obtain ⟨u, rfl⟩ : ∃ u : Z.moving.α ⊕ LongScalar Z → ℂ, v = u ∘ (listOrder Z).symm :=
    ⟨v ∘ listOrder Z, by funext i; simp⟩
  rw [FlagMatrix.mem_iff, blockMatrix_passes, FlagMatrix.mem_iff, blockMatrix_passes, hm, ha]

private theorem orthogonal_scalar {ι : Type} [DecidableEq ι] [Fintype ι] (A : BlockFrame ι)
    {B : ℝ} (hB : 1 ≤ B) : ∃ U : BlockFrame ι, U.tape = A.tape ∧ U.Bounded B := by
  obtain ⟨Q, hQ, hInv, hb⟩ := A.shows.toUnitary
  refine ⟨⟨A.degree, Q, hQ.unit⟩, hQ.eq, fun i j => ?_⟩
  change ‖Q i j‖ ≤ B ∧ ‖Q⁻¹ i j‖ ≤ B
  rw [hInv, conjTranspose_apply, norm_star]
  exact ⟨(hb i j).trans hB, (hb j i).trans hB⟩

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    (a : WireSide W h d R b) (w : ℕ)

local notation "Z" => systems W h d R I X O

private theorem kernel_iff (u : W.α → ℂ) (v : LongScalar Z → ℂ) :
    Sum.elim u v ∘ (listOrder Z).symm ∈
      Set.range (fun z => (a.presentation I X O w).vector z 0 0 0 0 0 0 0) ↔
      u ∈ Set.range (fun z => a.basis.movingVector z 0 0) ∧ v = 0 := by
  have hz : scalarVector (W := W) (h := h) (d := d) (R := R)
      (I := I) (X := X) (O := O) 0 0 0 0 0 0 = 0 := by
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rfl
  have image (z : a.source.forgotten.α → ℂ) :
      (a.presentation I X O w).vector z 0 0 0 0 0 0 0 =
        Sum.elim (a.basis.movingVector z 0 0) (0 : LongScalar Z → ℂ) ∘ (listOrder Z).symm := by
    rw [a.vector_eq, hz]
  constructor
  · rintro ⟨z, he⟩
    have ht := (listOrder Z).symm.surjective.injective_comp_right ((image z).symm.trans he)
    exact ⟨⟨z, funext fun i => congrFun ht (.inl i)⟩, funext fun i => (congrFun ht (.inr i)).symm⟩
  · rintro ⟨⟨z, rfl⟩, rfl⟩
    exact ⟨z, image z⟩

private theorem kernel_adapted {M : BlockFrame W.α} (m : a.MovingAdapted M)
    (U : BlockFrame (LongScalar Z)) :
    Adapted (blockMatrix Z M U).mat
      (Set.range fun z => (a.presentation I X O w).vector z 0 0 0 0 0 0 0) := by
  obtain ⟨J, hj⟩ := m.kernel
  let e := listOrder Z
  refine ⟨{i | Sum.elim (· ∈ J) (fun _ => False) (e.symm i)}, fun x => ?_⟩
  have he : (blockMatrix Z M U).mat *ᵥ x =
      Sum.elim (M.mat *ᵥ (x ∘ e ∘ Sum.inl)) (U.mat *ᵥ (x ∘ e ∘ Sum.inr)) ∘ e.symm := by
    change reindex e e (fromBlocks M.mat 0 0 U.mat) *ᵥ x = _
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm,
      fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  have hu : ∀ v, U.mat *ᵥ v = 0 ↔ v = 0 := by
    intro v
    exact ⟨fun h => Matrix.mulVec_injective_of_isUnit U.unit
      (h.trans (Matrix.mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
  rw [he, kernel_iff, hj, hu]
  constructor
  · rintro ⟨hm, h⟩ i
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i with
    | inl i => simpa [Function.comp_def] using hm i
    | inr i => intro _; exact congrFun h i
  · intro h
    refine ⟨fun i hi => h (e (.inl i)) (by simpa using hi), ?_⟩
    exact funext fun i => h (e (.inr i)) (by simp)

theorem arc_simultaneous {B : ℝ} (hB : 1 ≤ B)
    {N : BlockFrame W.α} (hm : a.MovingSimultaneous N B) (A : BlockFrame (LongScalar Z)) :
    Simultaneous (a.presentation I X O w) true (blockMatrix Z N A).tape B := by
  obtain ⟨M, hM, m, mb⟩ := hm
  obtain ⟨U, hU, ub⟩ := orthogonal_scalar A hB
  let V := blockMatrix Z M U
  have hv : V.cost ≤ B := blockMatrix_cost Z M U (zero_le_one.trans hB) mb ub
  rw [← blockMatrix_tape_eq Z hM hU]
  exact ⟨V.degree, V.mat, V.shows, (FlagMatrix.cost_le_iff _ _).mp hv, a.kernel_adapted w m U,
    fun h => Bool.noConfusion h⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
