import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common annulus for small perturbations of finitely many units

The finite family may contain all conjugates of every coordinate. No
choice of a place enters the radius or the bound for the reciprocals.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

theorem finite_annulus {I : Type} [Finite I] (z : I → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ i (d : ℂ), ‖d‖ < ε →
      z i + d ≠ 0 ∧ ‖z i + d‖ ≤ C ∧ ‖(z i + d)⁻¹‖ ≤ C := by
  obtain ⟨B, hB⟩ := Finite.exists_le (fun i => ‖z i‖ + ‖(z i)⁻¹‖)
  let M := max 1 B
  have hM : 1 ≤ M := le_max_left _ _
  have pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨min 1 (M⁻¹ / 2), 2 * M, by positivity, by linarith, ?_⟩
  intro i d hd
  have upper := (hB i).trans (le_max_right 1 B)
  have lower : M⁻¹ ≤ ‖z i‖ := by
    apply (inv_le_comm₀ pos (norm_pos_iff.mpr (hz i))).mpr
    rw [← norm_inv]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans upper
  obtain ⟨one, small⟩ := lt_min_iff.mp hd
  have sub : ‖z i‖ ≤ ‖z i + d‖ + ‖d‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z i + d) d
  have half : M⁻¹ / 2 < ‖z i + d‖ := by linarith
  have ne := lt_trans (by positivity : 0 < M⁻¹ / 2) half
  refine ⟨norm_pos_iff.mp ne, (norm_add_le _ _).trans ?_, ?_⟩
  · change ‖z i‖ + ‖(z i)⁻¹‖ ≤ M at upper
    linarith [norm_nonneg ((z i)⁻¹)]
  · rw [norm_inv, inv_le_comm₀ ne (by positivity), mul_inv_rev, ← div_eq_mul_inv]
    exact half.le

end SectionConjecture.LogBound.TorusExpansion
