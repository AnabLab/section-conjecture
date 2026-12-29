import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A smooth change of time for joining arcs

Each arc is constant during the first and last quarters of its allotted time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open scoped ContDiff

/-- A smooth parametrization of the unit interval with constant ends. -/
def param (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

theorem left {t : ℝ} (h : t ≤ 1 / 4) : param t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem right {t : ℝ} (h : 3 / 4 ≤ t) : param t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp] theorem zero : param 0 = 0 := left (by norm_num)

@[simp] theorem one : param 1 = 1 := right (by norm_num)

theorem mem (t : ℝ) : param t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem smooth : ContDiff ℝ ∞ param :=
  Real.smoothTransition.contDiff.comp (f := fun t => 2 * t - 1 / 2) (by fun_prop)

/-- The scalar factor multiplying the original velocity. -/
def speed : ℝ → ℝ := deriv param

theorem continuous_speed : Continuous speed :=
  smooth.continuous_deriv (by simp)

theorem hasDeriv (t : ℝ) : HasDerivAt param (speed t) t :=
  (smooth.differentiable (by simp) t).hasDerivAt

end SectionConjecture.LogBound.PlaneAnchor.Clock
