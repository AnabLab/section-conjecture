import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# A common plane coordinate for finitely many regular points

Choose a slope outside the finite set of forbidden ratios. The same
linear coordinate then has nonzero derivative in every given direction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

/-- A normalized projection transverse to a finite family of nonzero directions. -/
theorem common_projection {I : Type*} [Finite I] (P Q : I → ℂ)
    (h : ∀ i, P i ≠ 0 ∨ Q i ≠ 0) :
    ∃ k : ℂ × ℂ →L[ℂ] ℂ, k (1, 0) = 1 ∧ ∀ i, k (1, 0) * P i - k (0, 1) * Q i ≠ 0 := by
  obtain ⟨a, ha⟩ := (Set.finite_range (fun i => P i / Q i)).exists_notMem
  let k := ContinuousLinearMap.fst ℂ ℂ ℂ + a • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hx : k (1, 0) = 1 := by simp [k]
  have hy : k (0, 1) = a := by simp [k]
  refine ⟨k, hx, fun i => ?_⟩
  rw [hx, hy, one_mul]
  by_cases hq : Q i = 0
  · simpa [hq] using (h i).resolve_right (not_not.mpr hq)
  · exact fun he => ha ⟨i, (div_eq_iff hq).mpr (sub_eq_zero.mp he)⟩

end SectionConjecture.LogBound.PlaneAnchor.Arc
