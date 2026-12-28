import SectionConjecture.LogBound.PlaneAnchor.SquareAccess
import SectionConjecture.LogBound.PlaneAnchor.PencilExterior
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The transported square is the waist test in the local product chart
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Metric Filter Topology Smoothing
open scoped unitInterval

variable {d : ℕ} [NeZero d] (Q : TracedSquare d)

/-- One radius works for all parameters on the circle, with the very
same angular coordinate as the original square. -/
theorem TracedSquare.end_chart (hd : 3 ≤ d) (u : OpenPartialHomeomorph ℂ ℂ)
    (hsign : ∀ᶠ t : ℝ in 𝓝 0, Q.R 1 t ∈ u.source ∧ u (Q.R 1 t) = (t : ℂ)) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ t : I,
      let x := inPencil hd (rot d) (Q.xy 1 b t)
      let e := productChart hd (rot d) u
      x ∈ e.source ∧ ‖e x‖ = b ∧
      (e x).1 = (b : ℂ) * (Circle.exp (2 * Real.pi * Q.α t) : ℂ) := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp hsign
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with b hb hb'
  change 0 < b at hb
  have mem (x : ℝ) (hx : |x| ≤ 1) : b * x ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hb]
    exact (mul_le_of_le_one_right hb.le hx).trans_lt hb'
  intro t x e
  let c := 2 * Real.pi * Q.α t
  obtain ⟨sx, hx⟩ := h (mem (Real.sin c) (Real.abs_sin_le_one c))
  obtain ⟨sy, hy⟩ := h (mem (Real.cos c) (Real.abs_cos_le_one c))
  have haff : affinePair x = Q.xy 1 b t := at_affine hd _ _
  have hg : e x =
      ((b : ℂ) * (Circle.exp c : ℂ), (b : ℂ) * (Circle.exp (-c) : ℂ)) := by
    change neck u (affinePair x) = _
    rw [haff, neck_apply]
    change (u (Q.R 1 (b * Real.cos c)) + Complex.I * u (Q.R 1 (b * Real.sin c)),
      u (Q.R 1 (b * Real.cos c)) - Complex.I * u (Q.R 1 (b * Real.sin c))) = _
    rw [hx, hy, Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_cos]
    ext1 <;> ring
  refine ⟨⟨affine_in _, ?_⟩, ?_, congrArg Prod.fst hg⟩
  · change affinePair x ∈ (neck u).source
    rw [haff]
    exact ⟨sx, sy⟩
  · rw [hg, Prod.norm_def]
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb, max_self]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
