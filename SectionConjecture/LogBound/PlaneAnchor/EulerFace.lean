import SectionConjecture.LogBound.PlaneAnchor.FaceConnection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The residue identity along an exponential plot

This file extends the transverse logarithmic derivative across the puncture and recovers the
residue identity at zero, as in C2.12 of the plan on issue #2721 (work item #3626).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix Filter Topology

/-- Apply the transverse logarithmic derivative to a regular expansion
via the plot w exp z. At w = 0 the regular factor is stationary along
the plot, so the residue intertwines with the marked logarithm. -/
theorem euler_face {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hsq : A ^ 2 = 0) (c : ℂ) (hc : c ≠ 0)
    (U G : ℂ → Matrix n n ℂ)
    (hu : ∀ i j, AnalyticAt ℂ (fun w => U w i j) 0) (hunit : IsUnit (U 0))
    (hplot : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ τ : ℂ, ∀ i j,
      HasDerivAt (fun z : ℂ => ((1 + (τ + c⁻¹ * z) • A) * U (w * Complex.exp z)) i j)
        (((1 + τ • A) * U w * G w) i j) 0) :
    ∃ T : ℂ → Matrix n n ℂ, (∀ i j, AnalyticAt ℂ (fun w => T w i j) 0) ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), T w = G w) ∧
      A * U 0 = c • (U 0 * T 0) := by
  have hp : AnalyticAt ℂ (fun y : ℂ × ℂ ↦ y.2 * Complex.exp y.1) (0, 0) :=
    analyticAt_snd.mul analyticAt_fst.cexp
  have hv (i j : n) :
      AnalyticAt ℂ (fun y : ℂ × ℂ ↦ U (y.2 * Complex.exp y.1) i j) (0, 0) :=
    (hu i j).comp_of_eq hp (by simp)
  obtain ⟨T, hT, hTG, hd⟩ := face_connection A hsq c⁻¹
    (fun y : ℂ × ℂ ↦ U (y.2 * Complex.exp y.1)) G hv
    (by simpa using hunit) (by simpa using hplot)
  refine ⟨T, hT, hTG, ?_⟩
  have hzero : U 0 * T 0 - c⁻¹ • (A * U 0) = 0 := by
    ext i j
    have hd' : HasDerivAt (fun _ : ℂ ↦ U 0 i j)
        ((U 0 * T 0 - c⁻¹ • (A * U 0)) i j) 0 := by
      simpa only [zero_mul] using hd i j
    exact hd'.unique (hasDerivAt_const (0 : ℂ) (U 0 i j))
  rw [sub_eq_zero.mp hzero, smul_smul, mul_inv_cancel₀ hc, one_smul]

end SectionConjecture.LogBound.PlaneAnchor
