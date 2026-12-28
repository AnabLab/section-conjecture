import SectionConjecture.LogBound.SeedEstimates.WindowPathChange
import SectionConjecture.LogBound.PeriodFlags.JetDeck

/-!
# The same polynomial substitution on the moving restriction and its quotient

The section of the restriction need not be canonical. The integral left
inverse suffices. Apply the block change before passing to the quotient
and use its inverse for both membership tests. The quantified kernel
coordinate is unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction.Basis

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Matrix FlagInterpolation PeriodFlags

variable {W : FI} {h d R : ℕ} {a : Restriction W h d R} (b : a.Basis)

theorem path_push_iff {I : Type} [Fintype I] [DecidableEq I]
    (B : GL I ℂ) (F : Tape ℂ I) (k : ℤ) (x : I → ℂ) :
    x ∈ push B.val F k ↔ (B⁻¹).val *ᵥ x ∈ F k := by
  constructor
  · rintro ⟨y, hy, eq⟩
    change B.val *ᵥ y = x at eq
    rwa [← eq, gl_inv_mulVec_cancel]
  · intro hx
    exact ⟨_, hx, gl_mulVec_inv_cancel B x⟩

private theorem glSum_act (T : GL (Request h d) ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) :
    (glSum (T, (1 : GL (Coeff h d R) ℂ))).val *ᵥ Sum.elim P D =
      Sum.elim (T.val *ᵥ P) D := by
  rw [glSum_val, fromBlocks_mulVec, Units.val_one, one_mulVec, zero_mulVec, zero_mulVec,
    zero_add, add_zero]
  <;> rfl

def pathGL (T : GL (Request h d) ℤ) : GL W.α ℂ :=
  GeneralLinearGroup.map (Int.castRingHom ℂ) (b.pathChange T)

def quotientGL (R : ℕ) (T : GL (Request h d) ℤ) : GL (Ix h d R) ℂ :=
  GeneralLinearGroup.map (Int.castRingHom ℂ) (glSum (T, (1 : GL (Coeff h d R) ℤ)))

theorem quotientGL_inv (T : GL (Request h d) ℤ) :
    (quotientGL R T)⁻¹ = quotientGL R T⁻¹ := by
  unfold quotientGL
  rw [← map_inv, ← map_inv]
  change GeneralLinearGroup.map _ (glSum (T⁻¹, (1 : GL (Coeff h d R) ℤ)⁻¹)) = _
  rw [inv_one]

theorem pathGL_inv (T : GL (Request h d) ℤ) :
    (b.pathGL T)⁻¹ = b.pathGL T⁻¹ := by
  rw [pathGL, ← map_inv, pathChange_inv, pathGL]

theorem quotientGL_act (T : GL (Request h d) ℤ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) :
    (quotientGL R T).val *ᵥ Sum.elim P D =
      Sum.elim ((GeneralLinearGroup.map (Int.castRingHom ℂ) T).val *ᵥ P) D := by
  rw [quotientGL, map_glSum, _root_.map_one]
  exact glSum_act _ _ _

set_option maxHeartbeats 400000 in
/-- Apply separately to the active and the dormant tape. The right-hand
side is exactly the change made by the new determination of the row. -/
theorem shifted_step (T : GL (Request h d) ℤ)
    (A : Tape ℂ W.α) (F : Tape ℂ (Ix h d R)) (k : ℤ)
    (test : ∀ (P : Request h d → ℂ) (D : Coeff h d R → ℂ),
      (∃ u, b.movingVector u P D ∈ push ((b.pathGL T)⁻¹).val A k) ↔ Sum.elim P D ∈ F k)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    (∃ u, b.movingVector u P D ∈ A k) ↔
      Sum.elim P D ∈ push (quotientGL R T).val F k := by
  rw [path_push_iff, quotientGL_inv, quotientGL_act, ← test]
  apply exists_congr
  intro u
  rw [path_push_iff, inv_inv, pathGL, pathChange_vector, map_inv, gl_mulVec_inv_cancel]

end SectionConjecture.LogBound.JointPlan.Centres.Restriction.Basis
