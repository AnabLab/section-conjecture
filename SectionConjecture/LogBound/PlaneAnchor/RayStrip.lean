import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One strip joining two short rays over a face path

Let `p` be a path in the ambient face coordinates `X` from `x 0` to `y 0`, and let the rays
`x`, `y` have transverse times `exp (2πi a)` and `exp (2πi b)` which tend to zero. The theorem
`strip` joins the two rays by one continuous strip `I × I → X × ℂ`. Its first coordinate is the
position along the strip and its second coordinate is the ray parameter. Along the bottom edge
the strip is a path homotopic to `p`, at time zero, and near that edge it stays in any given open
set that contains `p` at time zero.

* The time `stripTime` interpolates the logarithms `a` and `b` linearly, so its norm is at most
  the larger of the two endpoint norms (`RayStrip.norm_stripQ_segment_le`). This gives continuity
  along the whole bottom edge without any control of the real parts of the logarithms
  (`RayStrip.continuous_stripTime`).
* The position at height `t` runs along `x` from `x t` back to `x 0`, then along `p`, then along
  `y` from `y 0` to `y t` (`RayStrip.row`).
* The tube lemma gives one neighbourhood of zero which works for the whole strip.

This is item C2.14 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Filter Topology
open scoped unitInterval

/-- The period-one exponential used for the transverse time. -/
def stripQ (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

/-- The time is zero on the face. No extension of the logarithms there
is assumed, even when the two rays have very different speeds. -/
def stripTime (a b : I → ℂ) (v : I × I) : ℂ :=
  if v.2 = 0 then 0 else
    stripQ ((1 - (v.1 : ℝ)) • a v.2 + (v.1 : ℝ) • b v.2)

namespace RayStrip

/-- The norm of `exp (2πi z)` depends only on the imaginary part of `z`. -/
theorem norm_stripQ (z : ℂ) : ‖stripQ z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  simp [stripQ, Complex.norm_exp]

/-- The period-one exponential is continuous. -/
theorem continuous_stripQ : Continuous stripQ := by
  unfold stripQ
  fun_prop

/-- On a segment the norm of `exp (2πi z)` is at most the larger of its values at the ends. -/
theorem norm_stripQ_segment_le (s : I) (z w : ℂ) :
    ‖stripQ ((1 - (s : ℝ)) • z + (s : ℝ) • w)‖ ≤ max ‖stripQ z‖ ‖stripQ w‖ := by
  have h0 := s.2.1
  have h1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
  have hpi := Real.two_pi_pos
  have him : ((1 - (s : ℝ)) • z + (s : ℝ) • w).im = (1 - (s : ℝ)) * z.im + s * w.im := by simp
  rw [norm_stripQ, norm_stripQ, norm_stripQ, him, le_max_iff, Real.exp_le_exp, Real.exp_le_exp,
    neg_le_neg_iff, neg_le_neg_iff, mul_le_mul_iff_right₀ hpi, mul_le_mul_iff_right₀ hpi]
  rcases le_total z.im w.im with h | h
  · left
    nlinarith [mul_le_mul_of_nonneg_left h h0]
  · right
    nlinarith [mul_le_mul_of_nonneg_left h h1]

/-- The interpolated time is continuous, also along the bottom edge. -/
theorem continuous_stripTime {a b : I → ℂ}
    (ca : ContinuousOn a (Set.Ioi 0)) (cb : ContinuousOn b (Set.Ioi 0))
    (ha : Tendsto (stripQ ∘ a) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (stripQ ∘ b) (𝓝[>] 0) (𝓝 0)) :
    Continuous (stripTime a b) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, t⟩
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, show stripTime a b (s, 0) = 0 by simp [stripTime], Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ᶠ r in 𝓝 (0 : I), 0 < r → ‖stripQ (a r)‖ < ε ∧ ‖stripQ (b r)‖ < ε := by
      refine eventually_nhdsWithin_iff.1 ?_
      filter_upwards [Metric.tendsto_nhds.1 ha ε hε, Metric.tendsto_nhds.1 hb ε hε] with r h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    filter_upwards [(continuous_snd.tendsto (s, (0 : I))).eventually hev] with v hv
    rw [dist_zero_right, stripTime]
    split_ifs with h0
    · simpa using hε
    · obtain ⟨h1, h2⟩ := hv (unitInterval.pos_iff_ne_zero.2 h0)
      exact (norm_stripQ_segment_le _ _ _).trans_lt (max_lt h1 h2)
  · have hpos : 0 < t := unitInterval.pos_iff_ne_zero.2 ht
    have hat : ContinuousAt (fun v : I × I ↦ a v.2) (s, t) :=
      ContinuousAt.comp (f := Prod.snd) (ca.continuousAt (Ioi_mem_nhds hpos)) continuousAt_snd
    have hbt : ContinuousAt (fun v : I × I ↦ b v.2) (s, t) :=
      ContinuousAt.comp (f := Prod.snd) (cb.continuousAt (Ioi_mem_nhds hpos)) continuousAt_snd
    have hs : ContinuousAt (fun v : I × I ↦ (v.1 : ℝ)) (s, t) := by fun_prop
    refine (continuous_stripQ.continuousAt.comp
      (((continuousAt_const (y := (1 : ℝ))).sub hs |>.smul hat).add (hs.smul hbt))).congr ?_
    filter_upwards [continuousAt_snd.eventually (isOpen_ne.mem_nhds ht)] with v hv
    exact (ite_eq_right hv).symm

variable {X : Type} [TopologicalSpace X]

/-- The initial part of a ray, from its value at `0` to its value at `t`. -/
def initial (x : C(I, X)) (t : I) : Path (x 0) (x t) where
  toFun s := x (s * t)
  source' := by simp
  target' := by simp

/-- The initial parts of a ray form a continuous family. -/
theorem continuous_initial (x : C(I, X)) :
    Continuous fun v : I × I ↦ initial x v.1 v.2 :=
  x.continuous.comp (continuous_snd.mul continuous_fst)

/-- The initial part of length zero is constant. -/
theorem initial_zero (x : C(I, X)) : initial x 0 = Path.refl (x 0) := by
  ext s
  simp [initial]

/-- The strip at height `t`: back along `x`, then along `p`, then out along `y`. -/
def row (x y : C(I, X)) (p : Path (x 0) (y 0)) (t : I) : Path (x t) (y t) :=
  (initial x t).symm.trans (p.trans (initial y t))

/-- The rows form a continuous family. -/
theorem continuous_row (x y : C(I, X)) (p : Path (x 0) (y 0)) :
    Continuous fun v : I × I ↦ row x y p v.1 v.2 := by
  have h1 := Path.symm_continuous_family (initial x) (continuous_initial x)
  have h2 := Path.trans_continuous_family (fun _ : I ↦ p) (p.continuous.comp continuous_snd)
    (initial y) (continuous_initial y)
  exact Path.trans_continuous_family (fun t ↦ (initial x t).symm) h1
    (fun t ↦ p.trans (initial y t)) h2

/-- The bottom row is `p` with constant segments inserted. -/
theorem row_zero (x y : C(I, X)) (p : Path (x 0) (y 0)) :
    row x y p 0 = (Path.refl (x 0)).trans (p.trans (Path.refl (y 0))) := by
  simp [row, initial_zero]

/-- The bottom row is homotopic to `p`. -/
theorem homotopic_row_zero (x y : C(I, X)) (p : Path (x 0) (y 0)) :
    p.Homotopic (row x y p 0) := by
  rw [row_zero]
  exact ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl p)).symm

/-- The bottom row stays on `p`. -/
theorem range_row_zero (x y : C(I, X)) (p : Path (x 0) (y 0)) :
    Set.range (row x y p 0) ⊆ Set.range p := by
  rw [row_zero, Path.trans_range, Path.trans_range, Path.refl_range, Path.refl_range]
  refine Set.union_subset ?_ (Set.union_subset subset_rfl ?_)
  · exact Set.singleton_subset_iff.2 ⟨0, p.source⟩
  · exact Set.singleton_subset_iff.2 ⟨1, p.target⟩

/-- The position map of the strip; the first coordinate runs along the strip, the second one
is the ray parameter. -/
def sheet (x y : C(I, X)) (p : Path (x 0) (y 0)) : C(I × I, X) where
  toFun v := row x y p v.2 v.1
  continuous_toFun := Continuous.comp (g := fun v : I × I ↦ row x y p v.1 v.2)
    (f := fun v : I × I ↦ (v.2, v.1)) (continuous_row x y p)
    (continuous_snd.prodMk continuous_fst)

/-- The position map at height `t` is the row at height `t`. -/
theorem sheet_apply (x y : C(I, X)) (p : Path (x 0) (y 0)) (i t : I) :
    sheet x y p (i, t) = row x y p t i := rfl

end RayStrip

/-- Two rays `x`, `y` whose transverse times `exp (2πi a)`, `exp (2πi b)` tend to zero are joined
by one continuous strip over a path `p'` of the face homotopic to `p`. Near the face the whole
strip stays in the open set `U` around `p`. -/
theorem strip {X : Type} [TopologicalSpace X] (x y : C(I, X))
    (p : Path (x 0) (y 0)) (U : Set (X × ℂ)) (ho : IsOpen U)
    (h : ∀ i, (p i, 0) ∈ U)
    (a b : I → ℂ) (ca : ContinuousOn a (Set.Ioi 0)) (cb : ContinuousOn b (Set.Ioi 0))
    (ha : Tendsto (stripQ ∘ a) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (stripQ ∘ b) (𝓝[>] 0) (𝓝 0)) :
    Continuous (stripTime a b) ∧
    ∃ (p' : Path (x 0) (y 0)) (u : C(I × I, X)), p.Homotopic p' ∧
      Set.range p' ⊆ Set.range p ∧
      (∀ i, u (i, 0) = p' i) ∧ (∀ t, u (0, t) = x t) ∧ (∀ t, u (1, t) = y t) ∧
      ∀ᶠ t in 𝓝 (0 : I), ∀ i, (u (i, t), stripTime a b (i, t)) ∈ U := by
  have ht := RayStrip.continuous_stripTime ca cb ha hb
  refine ⟨ht, RayStrip.row x y p 0, RayStrip.sheet x y p, RayStrip.homotopic_row_zero x y p,
    RayStrip.range_row_zero x y p, fun i ↦ RayStrip.sheet_apply x y p i 0,
    fun t ↦ (RayStrip.sheet_apply x y p 0 t).trans (RayStrip.row x y p t).source,
    fun t ↦ (RayStrip.sheet_apply x y p 1 t).trans (RayStrip.row x y p t).target, ?_⟩
  generalize hu : RayStrip.sheet x y p = u
  have hW : IsOpen {v : I × I | (u (v.2, v.1), stripTime a b (v.2, v.1)) ∈ U} :=
    ho.preimage ((u.continuous.prodMk ht).comp continuous_swap)
  have key : ∀ i : I, (u (i, 0), stripTime a b (i, 0)) ∈ U := by
    intro i
    obtain ⟨j, hj⟩ := RayStrip.range_row_zero x y p ⟨i, rfl⟩
    have h0 : (u (i, 0), stripTime a b (i, 0)) = (p j, 0) :=
      Prod.ext (by rw [← hu, RayStrip.sheet_apply, hj]) (ite_eq_left rfl)
    rw [h0]
    exact h j
  have hev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I))
    (P := fun t i : I ↦ (u (i, t), stripTime a b (i, t)) ∈ U)
    fun i _ ↦ hW.mem_nhds (key i)
  exact hev.mono fun t ht i ↦ ht i (Set.mem_univ i)

end SectionConjecture.LogBound.PlaneAnchor.Transport
