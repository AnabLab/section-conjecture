import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# Division by time at the central face

The negative of the critical value is divisible by time. Its quotient on
the central face is the negative derivative in the time direction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology
open OAI.NumberTheory.Transcendence.Analytic

/-- Factor a germ vanishing along the zero section, retaining its first time jet. -/
theorem divide_time {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {k : B × ℂ → ℂ} {p : B}
    (hk : AnalyticAt ℂ k (p, 0)) (hz : ∀ᶠ s in 𝓝 p, k (s, 0) = 0) :
    ∃ h : B × ℂ → ℂ, AnalyticAt ℂ h (p, 0) ∧
      (∀ᶠ t in 𝓝 (p, (0 : ℂ)), k t = -(t.2 * h t)) ∧
      ∀ᶠ s in 𝓝 p, h (s, 0) = -fderiv ℂ k (s, 0) (0, 1) := by
  have ha : AnalyticAt ℂ (fun t : B × ℂ => (t, t.1, (0 : ℂ))) (p, 0) :=
    analyticAt_id.prod (analyticAt_fst.prod analyticAt_const)
  have hd := (divDiff_analyticAt hk).comp_of_eq ha rfl
  refine ⟨fun t => -divDiff k t (t.1, 0) (0, 1),
    (((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : B × ℂ)).analyticAt _).comp hd).neg, ?_, ?_⟩
  · filter_upwards [ha.continuousAt.tendsto.eventually (divDiff_eventually hk),
      (continuous_fst.tendsto (p, (0 : ℂ))).eventually hz] with t he ht
    change divDiff k t (t.1, 0) (t - (t.1, 0)) = k t - k (t.1, 0) at he
    rw [ht, sub_zero] at he
    rw [mul_neg, neg_neg, ← smul_eq_mul, ← map_smul,
      show t.2 • ((0, 1) : B × ℂ) = t - (t.1, 0) by ext <;> simp, he]
  · exact Eventually.of_forall fun s => by simp

end SectionConjecture.LogBound.PlaneAnchor.Node
