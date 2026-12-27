import SectionConjecture.LogBound.CurveAnchor.ScaledLimit

/-!
# Quadratic growth of a Hom between two different ranks

The scaled periods have finite limits, giving linear growth separately.
The entrywise matrix norm then bounds the Hom by the product.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Filter Matrix Asymptotics
open scoped Topology Matrix.Norms.Elementwise Kronecker

variable {α n m : Type} [Fintype n] [Fintype m] {l : Filter α} {z : α → ℂ}

private theorem linear_bound {A : α → Matrix n n ℂ} (hz : Tendsto z l high)
    (ha : ∃ a, Tendsto (fun i => (z i)⁻¹ • A i) l (𝓝 a)) :
    A =O[l] (fun i => 1 + ‖z i‖) := by
  obtain ⟨a, h⟩ := ha
  have hz' : z =O[l] (fun i => 1 + ‖z i‖) :=
    IsBigO.of_norm_le fun _ => le_add_of_nonneg_left zero_le_one
  refine (hz'.smul (h.isBigO_one ℝ)).congr' ?_ (Eventually.of_forall fun i => by simp)
  filter_upwards [(LegendreTest.escapes hz).eventually (eventually_gt_atTop 0)] with i hi
  exact smul_inv_smul₀ (norm_pos_iff.mp hi) _

/-- The two factors of the Hom may have different ranks. -/
theorem hom_bound {A : α → Matrix n n ℂ} {B : α → Matrix m m ℂ} (hz : Tendsto z l high)
    (ha : ∃ a, Tendsto (fun i => (z i)⁻¹ • A i) l (𝓝 a))
    (hb : ∃ b, Tendsto (fun i => (z i)⁻¹ • B i) l (𝓝 b)) :
    (fun i => A i ⊗ₖ (B i)ᵀ) =O[l] (fun i => (1 + ‖z i‖)^2) := by
  have h := (linear_bound hz ha).norm_left.mul (linear_bound hz hb).norm_left
  refine IsBigO.trans (IsBigO.of_norm_le ?_) (h.congr_right fun i => (sq _).symm)
  intro i
  refine (Matrix.norm_le_iff (by positivity)).mpr fun x y => ?_
  rw [kronecker_apply, transpose_apply, norm_mul]
  exact mul_le_mul (norm_entry_le_entrywise_sup_norm _) (norm_entry_le_entrywise_sup_norm _)
    (norm_nonneg _) (norm_nonneg _)

end SectionConjecture.LogBound.PlaneAnchor
