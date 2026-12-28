import SectionConjecture.LogBound.JointPlan.Centres.LiftReindex
import SectionConjecture.LogBound.JointPlan.Centres.ListMarkers

/-!
# A change of quotient paths on the moving columns

The integral projection is fixed before choosing a lift. Extend a
polynomial substitution over the kernel and the coefficient block by
the identity, then over the complementary columns by the identity.
The same integral matrix acts on the display and on the digit labels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction.Basis

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open Matrix MarkedWires
open scoped Alphabet

variable {W : FI} {h d R : ℕ} {a : Restriction W h d R}
  (b : a.Basis) (T : GL (Request h d) ℤ)

def sourceChange (F : FI) (R : ℕ) (U : GL (Request h d) ℤ) :
    GL (Source F h d R) ℤ := glSum (1, glSum (U, 1))

def pathChange : GL W.α ℤ :=
  reindexUnit b.project_moving (sourceChange a.forgotten R T)

theorem pathChange_inv : (b.pathChange T)⁻¹ = b.pathChange T⁻¹ := by
  apply Units.ext
  change liftReindex b.moving b.project ((sourceChange a.forgotten R T)⁻¹).val = _
  simp only [sourceChange, ← map_inv, Prod.inv_mk, inv_one]
  rfl

theorem pathChange_columns : (b.pathChange T).val * b.moving =
    b.moving * (sourceChange a.forgotten R T).val :=
  liftReindex_columns b.project_moving _

theorem pathChange_project : b.project * (b.pathChange T).val =
    (sourceChange a.forgotten R T).val * b.project :=
  liftReindex_projection b.project_moving _

theorem pathChange_labels (K : Region) (v : Columns (Source a.forgotten h d R) K) :
    mv (b.pathChange T).val (mv b.moving v) =
      mv b.moving (mv (sourceChange a.forgotten R T).val v) := by
  rw [← mul_mv, pathChange_columns, mul_mv]

private theorem sourceChange_action (F : FI) (z : F.α → ℂ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    (sourceChange F R T).val.map (Int.castRingHom ℂ) *ᵥ Sum.elim z (Sum.elim P D) =
      Sum.elim z (Sum.elim (T.val.map (Int.castRingHom ℂ) *ᵥ P) D) := by
  change (fromBlocks (1 : Matrix F.α F.α ℤ) 0 0
    (fromBlocks T.val 0 0 (1 : Matrix (Coeff h d R) (Coeff h d R) ℤ))).map
    (Int.castRingHom ℂ) *ᵥ _ = _
  simp only [fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_mulVec, zero_mulVec,
    one_mulVec, zero_add, add_zero]
  <;> rfl

theorem pathChange_vector (z : a.forgotten.α → ℂ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    (GeneralLinearGroup.map (Int.castRingHom ℂ) (b.pathChange T)).val *ᵥ
      b.movingVector z P D =
      b.movingVector z ((GeneralLinearGroup.map (Int.castRingHom ℂ) T).val *ᵥ P) D := by
  let f := Int.castRingHom ℂ
  change (b.pathChange T).val.map f *ᵥ (b.moving.map f *ᵥ Sum.elim z (Sum.elim P D)) =
    b.moving.map f *ᵥ Sum.elim z (Sum.elim (T.val.map f *ᵥ P) D)
  rw [mulVec_mulVec, ← Matrix.map_mul, pathChange_columns, Matrix.map_mul,
    ← mulVec_mulVec, sourceChange_action]

private theorem sourceChange_weights (F : FI) (m : F.α → ℝ)
    (low : ∀ i j, T.val i j ≠ 0 → i.degree ≤ j.degree) :
    ∀ i j, (sourceChange F R T).val i j ≠ 0 →
      Sum.elim m movingWeight i ≤ Sum.elim m movingWeight j := by
  intro i j nz
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals simp only [sourceChange, glSum_val, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Units.val_one,
    Matrix.zero_apply, ne_eq, Matrix.one_apply, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] at nz
  all_goals try exact (nz trivial).elim
  · subst j
    exact le_rfl
  · change (R : ℝ) + (i.degree : ℝ) / 2 ≤ (R : ℝ) + (j.degree : ℝ) / 2
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast low i j nz)
      (by norm_num))
  · subst j
    exact le_rfl

theorem pathChange_weights {μ : W.α → ℝ} {m : a.forgotten.α → ℝ}
    (down : ∀ i j, b.moving i j ≠ 0 → μ i ≤ Sum.elim m movingWeight j)
    (back : ∀ j i, b.project j i ≠ 0 → Sum.elim m movingWeight j ≤ μ i)
    (low : ∀ i j, T.val i j ≠ 0 → i.degree ≤ j.degree) :
    ∀ i j, (b.pathChange T).val i j ≠ 0 → μ i ≤ μ j :=
  liftReindex_weights down back (sourceChange_weights T _ m low)

end SectionConjecture.LogBound.JointPlan.Centres.Restriction.Basis
