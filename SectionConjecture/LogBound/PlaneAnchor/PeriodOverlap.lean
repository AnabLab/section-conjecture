import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Topology.Separation.Lemmas

/-!
# Constant rational comparison on connected period overlaps

This file proves C2 step 14 of the plan on issue #2721, as specified in issue #3479:
continuous period matrices for pointwise markings over common locations differ by one
rational matrix on a connected parameter space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Matrix

/-- On a connected overlap compare two pointwise choices of markings by
one rational matrix. Only their period matrices need to be continuous. -/
theorem period_overlap {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : Panel 2 H n) {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    (s t : T → H.Mark) (e : ∀ i, H.loc (s i) = H.loc (t i))
    (hs : Continuous (fun i => (V.P (s i)).val))
    (ht : Continuous (fun i => (V.P (t i)).val)) :
    ∃ B : GL n ℚ, ∀ i, V.shift (s i) (t i) (e i) = B := by
  classical
  let A (i : T) := V.shift (s i) (t i) (e i)
  let M (i : T) := (V.P (t i)).val * (V.P (s i)).val⁻¹
  have hM (i : T) : (A i).val.map (algebraMap ℚ ℂ) = M i := by
    change (GeneralLinearGroup.map (algebraMap ℚ ℂ) (A i)).val = M i
    have h : GeneralLinearGroup.map (algebraMap ℚ ℂ) (A i) =
        V.P (t i) * (V.P (s i))⁻¹ :=
      eq_mul_inv_iff_mul_eq.mpr (V.P_eq (s i) (t i) (e i)).symm
    rw [h, Units.val_mul, Matrix.coe_units_inv]
  have hinv : Continuous (fun i ↦ (V.P (s i)).val⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun i ↦ ?_
    apply (continuousAt_matrix_inv _ ?_).comp hs.continuousAt
    simpa only [Ring.inverse_eq_inv'] using
      continuousAt_inv₀ (isUnits_det_units (V.P (s i))).ne_zero
  have hc : Continuous M := ht.mul hinv
  let i₀ : T := Classical.ofNonempty
  refine ⟨A i₀, fun i ↦ ?_⟩
  apply Units.ext
  ext a b
  apply (algebraMap ℚ ℂ).injective
  have hsub : Set.range (fun j ↦ M j a b) ⊆ Set.range (algebraMap ℚ ℂ) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨(A j).val a b, ?_⟩
    exact congrArg (fun N : Matrix n n ℂ ↦ N a b) (hM j)
  have hconst := (Set.countable_range (algebraMap ℚ ℂ)).isTotallyDisconnected _ hsub
    (isPreconnected_range (hc.matrix_elem a b))
  have h := hconst (Set.mem_range_self i) (Set.mem_range_self i₀)
  rw [← hM i, ← hM i₀] at h
  exact h

end SectionConjecture.LogBound.PlaneAnchor
