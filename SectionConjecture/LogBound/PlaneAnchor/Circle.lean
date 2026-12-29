import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A semialgebraic contour with a bounded logarithm

The product of two upper semicircles, traversed consecutively, runs through the
unit circle. Lift the path under the exponential from zero and restrict the
parameter of the lift to the closed unit interval.
-/

open OAI.NumberTheory.Transcendence Geo

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

/-- A parametrized unit circle with a continuous bounded logarithm based at zero. -/
structure Contour where
  z : ℝ → ℂ
  l : ℝ → ℂ
  continuous_z : Continuous z
  sa : Geo.SA Set.univ z
  start : z 0 = 1
  unit : ∀ t, ‖z t‖ = 1
  outside : ∀ t, t ∉ Set.Ioo (0 : ℝ) 1 → z t = 1
  covers : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ∃ t : ℝ, z t = w
  continuous_l : Continuous l
  zero : l 0 = 0
  exp_l : ∀ t, Complex.exp (l t) = z t
  bound : ∃ C : ℝ, ∀ t, ‖l t‖ ≤ C

private def clip (x : ℝ) : ℝ := min 1 (max (-1) x)

private def arc (x : ℝ) : ℂ := ⟨clip x, Real.sqrt (1 - clip x ^ 2)⟩

private def turn (t : ℝ) : ℂ := arc (1 - 4 * t) * arc (3 - 4 * t)

private lemma continuous_arc : Continuous arc := by
  change Continuous (fun t : ℝ =>
    Complex.equivRealProdCLM.symm (clip t, Real.sqrt (1 - clip t ^ 2)))
  unfold clip
  fun_prop

private lemma continuous_turn : Continuous turn :=
  (continuous_arc.comp (show Continuous (fun t : ℝ => 1 - 4 * t) by fun_prop)).mul
    (continuous_arc.comp (show Continuous (fun t : ℝ => 3 - 4 * t) by fun_prop))

private lemma sa_turn : Geo.SA Set.univ turn := by
  unfold turn arc clip
  sadef

private lemma norm_arc (x : ℝ) : ‖arc x‖ = 1 := by
  have ha : -1 ≤ clip x := le_min (by norm_num) (le_max_left ..)
  have hb : clip x ≤ 1 := min_le_left ..
  have h : 0 ≤ 1 - clip x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)]
  rw [Complex.norm_def, Complex.normSq_apply]
  change Real.sqrt (clip x * clip x + Real.sqrt (1 - clip x ^ 2) * Real.sqrt (1 - clip x ^ 2)) = _
  rw [Real.mul_self_sqrt h, show clip x * clip x + (1 - clip x ^ 2) = 1 by ring, Real.sqrt_one]

private lemma norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  rw [turn, norm_mul, norm_arc, norm_arc, mul_one]

private lemma arc_left {x : ℝ} (hx : x ≤ -1) : arc x = -1 := by
  unfold arc clip
  rw [max_eq_left hx, min_eq_right (by norm_num)]
  apply Complex.ext <;> norm_num

private lemma arc_right {x : ℝ} (hx : 1 ≤ x) : arc x = 1 := by
  unfold arc clip
  rw [min_eq_left (hx.trans (le_max_right ..))]
  apply Complex.ext <;> norm_num

private lemma arc_im {w : ℂ} (hw : ‖w‖ = 1) (hi : 0 ≤ w.im) : arc w.re = w := by
  have hb := Complex.abs_re_le_norm w
  rw [hw, abs_le] at hb
  have hs := Complex.sq_norm_sub_sq_re w
  rw [hw, one_pow] at hs
  unfold arc clip
  rw [max_eq_right hb.1, min_eq_right hb.2, hs, Real.sqrt_sq hi]

private lemma outside_turn (t : ℝ) (h : t ∉ Set.Ioo (0 : ℝ) 1) : turn t = 1 := by
  unfold turn
  by_cases ht : t ≤ 0
  · rw [arc_right (by linarith : 1 ≤ 1 - 4 * t), arc_right (by linarith : 1 ≤ 3 - 4 * t),
      one_mul]
  · have ht' : 1 ≤ t := le_of_not_gt (fun h' => h ⟨lt_of_not_ge ht, h'⟩)
    rw [arc_left (by linarith : 1 - 4 * t ≤ -1), arc_left (by linarith : 3 - 4 * t ≤ -1),
      neg_one_mul, neg_neg]

private lemma covers_turn (w : ℂ) (hw : w ∈ frontier (Metric.ball (0 : ℂ) 1)) :
    ∃ t, turn t = w := by
  have h := Metric.frontier_ball_subset_sphere hw
  rw [Metric.mem_sphere, dist_zero_right] at h
  have hb := Complex.abs_re_le_norm w
  rw [h, abs_le] at hb
  rcases le_total 0 w.im with hi | hi
  · refine ⟨(1 - w.re) / 4, ?_⟩
    rw [turn, show 1 - 4 * ((1 - w.re) / 4) = w.re by ring, arc_im h hi,
      arc_right (by linarith [hb.1] : 1 ≤ 3 - 4 * ((1 - w.re) / 4)), mul_one]
  · refine ⟨(3 + w.re) / 4, ?_⟩
    have hm : arc (-w).re = -w := arc_im (by rwa [norm_neg]) (by simpa using hi)
    rw [turn, arc_left (by linarith [hb.1] : 1 - 4 * ((3 + w.re) / 4) ≤ -1),
      show 3 - 4 * ((3 + w.re) / 4) = (-w).re by rw [Complex.neg_re]; ring,
      hm, neg_one_mul, neg_neg]

/-- Traverse both halves of the circle and lift the path through the exponential. -/
theorem exists_contour : Nonempty Contour := by
  have h0 : turn 0 = 1 := outside_turn _ (by simp)
  have nz (a : ℝ) : turn a ∈ ({0}ᶜ : Set ℂ) := by
    change turn a ≠ 0
    intro h
    simpa [h] using norm_turn a
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨turn, continuous_turn⟩ : C(ℝ, ℂ)) (a₀ := 0) (e₀ := 0) (Complex.exp_zero.trans h0.symm) nz
  let c (t : ℝ) := max 0 (min 1 t)
  have cm (t : ℝ) : c t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have eq (t : ℝ) : turn (c t) = turn t := by
    by_cases ha : t ≤ 0
    · rw [show c t = 0 from max_eq_left ((min_le_right ..).trans ha), h0,
        outside_turn t (fun ht => not_lt_of_ge ha ht.1)]
    by_cases hb : 1 ≤ t
    · rw [show c t = 1 by simp [c, min_eq_left hb], outside_turn 1 (by simp),
        outside_turn t (fun ht => not_lt_of_ge hb ht.2)]
    · rw [show c t = t by unfold c; rw [min_eq_right (le_of_not_ge hb),
        max_eq_right (le_of_not_ge ha)]]
  obtain ⟨C, hC⟩ := (show IsCompact (Set.Icc (0 : ℝ) 1) from isCompact_Icc)
    |>.exists_bound_of_continuousOn g.continuous.continuousOn
  refine ⟨⟨turn, g ∘ c, continuous_turn, sa_turn, h0, norm_turn, outside_turn, covers_turn,
    g.continuous.comp (by unfold c; fun_prop), ?_, ?_, ⟨C, fun t => hC _ (cm t)⟩⟩⟩
  · simp [c, hg0]
  · intro t
    exact (congrFun hg (c t)).trans (eq t)

end SectionConjecture.LogBound.PlaneAnchor.Face
