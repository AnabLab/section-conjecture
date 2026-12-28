import SectionConjecture.LogBound.JointPlan.Centres.ShiftedMovingRead
import SectionConjecture.LogBound.JointPlan.Centres.MovingAdapted
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedTransport

/-!
# Transport a simultaneous moving basis by an integral change of paths

The polynomial translation fixes the constant line pointwise. Both
directions preserve the forgotten kernel and every preliminary space.
The cost depends only on the integral diagram and the chosen origin,
so the two moving flags can be transported with the same factor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open FlagInterpolation MarkedWires Matrix PeriodFlags ShortTranslations
open Restriction Restriction.Basis

variable {W : FI} {h d R : ℕ} {band : CentralBand}

private theorem translate_origin (d : ℕ) (z : Fin h → ℤ) :
    (GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z)).val *ᵥ
        (Pi.single (DigitBlocks.origin h d) 1 : Request h d → ℂ) =
      (Pi.single (DigitBlocks.origin h d) 1 : Request h d → ℂ) := by
  have h0 : Finsupp.equivFunOnFinite.symm (DigitBlocks.origin h d).exp = 0 :=
    Finsupp.ext fun _ => rfl
  have ho : (ordinary ℂ h d (Pi.single (DigitBlocks.origin h d) 1) :
      MvPolynomial (Fin h) ℂ) = 1 := by
    change Fintype.linearCombination ℂ
      (fun μ : Request h d => MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm μ.exp) (1 : ℂ)) (Pi.single (DigitBlocks.origin h d) 1) = 1
    rw [Fintype.linearCombination_apply_single, h0, one_smul, MvPolynomial.monomial_zero',
      MvPolynomial.C_1]
  apply ordinary_injective
  apply Subtype.ext
  change (ordinary ℂ h d ((translateGL d z).val.map (Int.cast : ℤ → ℂ) *ᵥ
    Pi.single (DigitBlocks.origin h d) 1) : MvPolynomial (Fin h) ℂ) = _
  simp only [ordinary_translateGL, ho, _root_.map_one]

private theorem translate_polySpace (z : Fin h → ℤ) (mode : Preliminary)
    {P : Request h d → ℂ} (hp : P ∈ mode.polySpace h d) :
    (GeneralLinearGroup.map (Int.castRingHom ℂ) (translateGL d z)).val *ᵥ P ∈
      mode.polySpace h d := by
  cases mode with
  | full => exact Submodule.mem_top
  | constant =>
    rw [Preliminary.polySpace, constantLine, Submodule.mem_span_singleton] at hp ⊢
    obtain ⟨t, rfl⟩ := hp
    exact ⟨t, by rw [Matrix.mulVec_smul, translate_origin]⟩
  | zero | scalar =>
    rw [Preliminary.polySpace, Submodule.mem_bot] at hp ⊢
    rw [hp, Matrix.mulVec_zero]

variable (a : WireSide W h d R band) (z : Fin h → ℤ)

theorem pathGL_kernel (u : a.source.forgotten.α → ℂ) :
    (a.basis.pathGL (translateGL d z)).val *ᵥ a.basis.movingVector u 0 0 =
      a.basis.movingVector u 0 0 := by
  rw [pathGL, pathChange_vector, Matrix.mulVec_zero]

private theorem pathGL_slice (mode : Preliminary) {x : W.α → ℂ} (hx : x ∈ a.movingSlice mode) :
    (a.basis.pathGL (translateGL d z)).val *ᵥ x ∈ a.movingSlice mode := by
  obtain ⟨u, P, D, rfl, hp⟩ := hx
  exact ⟨u, _, D, a.basis.pathChange_vector (translateGL d z) u P D, translate_polySpace z mode hp⟩

/-- The same column subsets display all the preliminary spaces after
changing the paths. The D coordinates are free in every moving slice. -/
theorem pathGL_slice_iff (mode : Preliminary) (x : W.α → ℂ) :
    (a.basis.pathGL (translateGL d z)).val *ᵥ x ∈ a.movingSlice mode ↔
      x ∈ a.movingSlice mode := by
  refine ⟨fun hx => ?_, a.pathGL_slice z mode⟩
  have h₁ := a.pathGL_slice (-z) mode hx
  rwa [← translateGL_inv, ← pathGL_inv, gl_inv_mulVec_cancel] at h₁

theorem pathGL_kernel_iff (x : W.α → ℂ) :
    (a.basis.pathGL (translateGL d z)).val *ᵥ x ∈
        Set.range (fun u => a.basis.movingVector u 0 0) ↔
      x ∈ Set.range (fun u => a.basis.movingVector u 0 0) := by
  constructor
  · rintro ⟨u, e⟩
    refine ⟨u, Matrix.mulVec_injective_of_isUnit
      (a.basis.pathGL (translateGL d z)).isUnit ?_⟩
    exact (a.pathGL_kernel z u).trans e
  · rintro ⟨u, rfl⟩
    exact ⟨u, (a.pathGL_kernel z u).symm⟩

def pathFrame (M : BlockFrame W.α) : BlockFrame W.α where
  degree := M.degree
  mat := (a.basis.pathGL (translateGL d z)).val * M.mat
  unit := (a.basis.pathGL (translateGL d z)).isUnit.mul M.unit

theorem pathFrame_tape (M : BlockFrame W.α) :
    (a.pathFrame z M).tape = push (a.basis.pathGL (translateGL d z)).val M.tape :=
  push_mul (a.basis.pathGL (translateGL d z)).val M.mat (std M.degree)

theorem MovingAdapted.pathChange {a : WireSide W h d R band} {M : BlockFrame W.α}
    (u : a.MovingAdapted M) (z : Fin h → ℤ) : a.MovingAdapted (a.pathFrame z M) := by
  constructor
  · obtain ⟨J, hJ⟩ := u.kernel
    refine ⟨J, fun x => ?_⟩
    change ((a.basis.pathGL (translateGL d z)).val * M.mat) *ᵥ x ∈
      Set.range (fun v => a.basis.movingVector v 0 0) ↔ _
    rw [← Matrix.mulVec_mulVec, a.pathGL_kernel_iff, hJ]
  · intro mode hm
    obtain ⟨J, hJ⟩ := u.rows mode hm
    refine ⟨J, fun x => ?_⟩
    change ((a.basis.pathGL (translateGL d z)).val * M.mat) *ᵥ x ∈ a.movingSlice mode ↔ _
    rw [← Matrix.mulVec_mulVec, a.pathGL_slice_iff, hJ]

/-- A single factor suffices for the forward and inverse matrices.
The maximum with one covers the empty block. -/
def pathCost : ℝ :=
  let S := (a.basis.pathGL (translateGL d z)).val
  max 1 (Fintype.card W.α * max (entrySum S) (entrySum S⁻¹))

theorem one_le_pathCost : 1 ≤ a.pathCost z := le_max_left _ _

theorem pathFrame_bounded {B : ℝ} {M : BlockFrame W.α} (u : M.Bounded B) :
    (a.pathFrame z M).Bounded (a.pathCost z * B) := by
  let S := (a.basis.pathGL (translateGL d z)).val
  let C := max (entrySum S) (entrySum S⁻¹)
  have h₁ (i j) : ‖S i j‖ ≤ C := (norm_le_entrySum S i j).trans (le_max_left _ _)
  have h₂ (i j) : ‖S⁻¹ i j‖ ≤ C := (norm_le_entrySum S⁻¹ i j).trans (le_max_right _ _)
  intro i j
  have hB := (norm_nonneg _).trans (u i j).1
  have bound : Fintype.card W.α * (C * B) ≤ a.pathCost z * B := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  change ‖(S * M.mat) i j‖ ≤ _ ∧ ‖(S * M.mat)⁻¹ i j‖ ≤ _
  rw [Matrix.mul_inv_rev]
  refine ⟨(transport_entry_mul_le h₁ (fun i j => (u i j).1) i j).trans bound, ?_⟩
  rw [mul_comm C B] at bound
  exact (transport_entry_mul_le (fun i j => (u i j).2) h₂ i j).trans bound

/-- Apply this to either of the two moving flags, using just the tape
equality. In particular the supplied frame itself need not be adapted. -/
theorem MovingSimultaneous.pathChange {a : WireSide W h d R band}
    {F G : BlockFrame W.α} {B : ℝ} (u : a.MovingSimultaneous F B) (z : Fin h → ℤ)
    (eq : G.tape = push (a.basis.pathGL (translateGL d z)).val F.tape) :
    a.MovingSimultaneous G (a.pathCost z * B) := by
  obtain ⟨M, e, hM, bM⟩ := u
  exact ⟨a.pathFrame z M, by rw [pathFrame_tape, e, eq], hM.pathChange z,
    a.pathFrame_bounded z bM⟩

section Weights

variable {μ : W.α → ℝ}
    (down : ∀ i j, a.basis.moving i j ≠ 0 → μ i ≤ Sum.elim a.forgotten movingWeight j)
    (back : ∀ j i, a.basis.project j i ≠ 0 → Sum.elim a.forgotten movingWeight j ≤ μ i)

include down back in
theorem integral_path_weights :
    (∀ i j, (a.basis.pathChange (translateGL d z)).val i j ≠ 0 → μ i ≤ μ j) ∧
    (∀ i j, ((a.basis.pathChange (translateGL d z))⁻¹).val i j ≠ 0 → μ i ≤ μ j) := by
  rw [pathChange_inv, translateGL_inv]
  exact ⟨a.basis.pathChange_weights _ down back (translateGL_degree d z),
    a.basis.pathChange_weights _ down back (translateGL_degree d (-z))⟩

private theorem map_cutoff {U : GL W.α ℤ} (low : ∀ i j, U.val i j ≠ 0 → μ i ≤ μ j)
    {r : ℝ} {x : W.α → ℂ} (hx : x ∈ cutoff μ r) :
    (GeneralLinearGroup.map (Int.castRingHom ℂ) U).val *ᵥ x ∈ cutoff μ r := by
  intro i hi
  change (U.val.map (Int.cast : ℤ → ℂ) *ᵥ x) i = 0
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases e : U.val i j = 0
  · rw [Matrix.map_apply, e, Int.cast_zero, zero_mul]
  · rw [hx j (hi.trans_le (low i j e)), mul_zero]

include down back in
theorem pathGL_cutoff_iff (r : ℝ) (x : W.α → ℂ) :
    (a.basis.pathGL (translateGL d z)).val *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff μ r := by
  obtain ⟨u, v⟩ := a.integral_path_weights z down back
  refine ⟨fun hx => ?_, map_cutoff (W := W) u⟩
  have t := map_cutoff (W := W) v hx
  rw [map_inv] at t
  change ((a.basis.pathGL (translateGL d z))⁻¹).val *ᵥ
    ((a.basis.pathGL (translateGL d z)).val *ᵥ x) ∈ cutoff μ r at t
  rwa [gl_inv_mulVec_cancel] at t

include down back in
theorem pathGL_twist_cutoff_iff (energy r : ℝ) (x : W.α → ℂ) :
    (a.basis.pathGL (translateGL d z)).val *ᵥ x ∈ cutoff (twistMarker R energy μ) r ↔
      x ∈ cutoff (twistMarker R energy μ) r := by
  rw [twist_cutoff, twist_cutoff, a.pathGL_cutoff_iff z down back]

end Weights
end SectionConjecture.LogBound.JointPlan.Centres.WireSide
