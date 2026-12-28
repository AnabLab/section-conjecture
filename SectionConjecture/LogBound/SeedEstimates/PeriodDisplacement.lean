import SectionConjecture.LogBound.SeedEstimates.AnalyticReturn
import Mathlib.Analysis.Complex.Schwarz

/-!
# Uniform displacement of the central period on a compact window

The comparison is made at the centre of the generating disc. The
auxiliary argument of the Schwarz lemma is the displacement parameter.
The constant is independent of the lifted disc and of the two entry indices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree MatrixAnalytic Metric
open scoped Matrix.Norms.Elementwise

private theorem displacement_le {f : ℂ → ℂ} {r C : ℝ}
    (ha : ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < r) :
    ‖f z - f 0‖ ≤ 2 * C / r * ‖z‖ := by
  have hr := (norm_nonneg z).trans_lt hz
  have maps : Set.MapsTo f (ball (0 : ℂ) r) (closedBall (f 0) (2 * C)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb w hw) (hb 0 (mem_ball_self hr)))
  have hd : DifferentiableOn ℂ f (ball 0 r) :=
    fun w hw => (ha w hw).differentiableAt.differentiableWithinAt
  simpa only [dist_eq_norm, sub_zero] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd maps (mem_ball_zero_iff.mpr hz)

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {E : Subtype P}
    [Tangent.Current] {d : Subtype P} {N : Generators d} {B : Tests N}

theorem LivePlan.period_displacement [HodgeMetric.Rules]
    (s : LivePlan (admissible d B.selection) E) (W : Set E.1.Mark) (hw : IsCompact W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ) (p : ℂ → EmbeddingReturn E.1),
      (∀ z ∈ ball (0 : ℂ) r, (p z).y ∈ W) →
      (∀ z ∈ ball (0 : ℂ) r, ContinuousAt (fun t => (p t).y) z) →
      (∀ z ∈ ball (0 : ℂ) r, ∀ a, AnalyticAt ℂ (fun t => E.1.eval (p t).y a) z) →
      ∀ z : ℂ, ‖z‖ < r → ∀ i j,
        ‖(s.root.shot (p z)).P.val i j - (s.root.shot (p 0)).P.val i j‖ ≤ C / r * ‖z‖ ∧
        ‖(s.root.shot (p z)).P⁻¹.val i j - (s.root.shot (p 0)).P⁻¹.val i j‖ ≤ C / r * ‖z‖ := by
  obtain ⟨_, M, bound⟩ := s.plan.landing_periods W hw
    (Requests.period_bounds (B := B) s.plan s.allowed W hw)
  refine ⟨max 1 (2 * M), le_max_left .., fun r p h hc he z hz i j => ?_⟩
  let g := fun t => (s.root.shot (p t)).P
  have an (t) (ht : t ∈ ball (0 : ℂ) r) : AnalyticAt ℂ (fun w => (g w).val) t :=
    s.period_analytic (isOpen_ball.mem_nhds ht) hc he
  have cost : 2 * M / r * ‖z‖ ≤ max 1 (2 * M) / r * ‖z‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..)
      ((norm_nonneg z).trans hz.le)) (norm_nonneg z)
  constructor
  · exact (displacement_le (f := fun w => (g w).val i j)
      (fun t ht => (an t ht).matrix_apply i j)
      (fun t ht => (bound (p t) (h t ht) i j).1) hz).trans cost
  · exact (displacement_le (f := fun w => (g w)⁻¹.val i j)
      (fun t ht => (analytic_inverse_period g (an t ht)).matrix_apply i j)
      (fun t ht => (bound (p t) (h t ht) i j).2) hz).trans cost

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
