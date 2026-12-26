import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.JensenFormula
import SectionConjecture.LogBound.Trace.Estimate

/-!
# Depth from a section in a smooth metric

Addendum Proposition 41, Step 1, and trmark 437–483. Take the local
equations of the excluded divisor in Lie coordinates, with the metric
written as a positive smooth factor. The factor has a uniform lower
second difference bound on a period cell, including at zeros of the
section. The logarithm of the absolute value of the local equation
has the mean value property away from the zeros. Thus the curvature
cost is independent of the depth cutoff.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Trace

noncomputable section

open Set Filter Topology Metric

variable {g : ℕ} {B : Basis g} {N : Space g → ℝ}

/-- Pullback of the norm of a holomorphic section. The weight is
the logarithm of the norm of a local frame. -/
structure SectionNorm (B : Basis g) (N : Space g → ℝ) : Prop where
  periodic : Periodic B N
  chart : ∀ x, ∃ (f : Space g → ℂ) (w : Space g → ℝ),
    AnalyticAt ℂ f x ∧ ContDiffAt ℝ 2 w x ∧
    ∀ᶠ z in 𝓝 x, N z = ‖f z‖ * Real.exp (w z)

namespace SectionNorm

theorem nonneg (h : SectionNorm B N) (x : Space g) : 0 ≤ N x := by
  obtain ⟨f, w, _, _, he⟩ := h.chart x
  rw [he.self_of_nhds]
  positivity

theorem continuous (h : SectionNorm B N) : Continuous N := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨f, w, hf, hw, he⟩ := h.chart x
  exact (hf.continuousAt.norm.mul hw.continuousAt.rexp).congr (he.mono fun _ h => h.symm)

/-- An estimate on a small closed ball about each nearby centre. -/
private theorem lower {w : Space g → ℝ} {x : Space g} (hw : ContDiffAt ℝ 2 w x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, ∀ᶠ h in 𝓝 (0 : Space g),
      w y + fderiv ℝ w y h ≤ w (y + h) + K * ‖h‖ ^ 2 := by
  obtain ⟨K, s, hs, hK⟩ := (hw.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
    (hw.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
  refine ⟨K, K.coe_nonneg, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr (hd.and hs)] with y hy
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hy
  filter_upwards [ball_mem_nhds (0 : Space g) hr] with h hh
  have hh' : closedBall y ‖h‖ ⊆ {z | DifferentiableAt ℝ w z ∧ z ∈ s} :=
    (closedBall_subset_ball (by simpa using hh : ‖h‖ < r)).trans hr'
  have hb (z) (hz : z ∈ closedBall y ‖h‖) :
      ‖fderiv ℝ w z - fderiv ℝ w y‖ ≤ K * ‖h‖ := by
    refine (hK.norm_sub_le (hh' hz).2 hy.self_of_nhds.2).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz)
      K.coe_nonneg
  have he := (convex_closedBall y ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hh' hz).1) hb (mem_closedBall_self (norm_nonneg h))
      (show y + h ∈ closedBall y ‖h‖ by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at he
  linarith only [(abs_le.mp he).1]

private theorem quadratic (x h : Space g) :
    2 * (square x + ‖h‖ ^ 2) ≤ square (x + h) + square (x - h) := by
  have hq : 0 ≤ square h := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hle : ‖h‖ ^ 2 ≤ square h := by
    rw [← Real.le_sqrt (norm_nonneg _) hq, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (f := fun j => Complex.normSq (h j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  simp only [square, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, Pi.sub_apply, Complex.normSq_add, Complex.normSq_sub]
  ring

/-- Coordinates centred at the evaluation point. This condition
transports unchanged under a period translation. -/
private def Weight (N : Space g → ℝ) (C : ℝ) (x : Space g) : Prop :=
  ∃ (f : Space g → ℂ) (w : Space g → ℝ), AnalyticAt ℂ f 0 ∧
    (∀ᶠ h in 𝓝 0, ContinuousAt w h ∧ N (x + h) = ‖f h‖ * Real.exp (w h)) ∧
    ∀ᶠ h in 𝓝 0, 2 * w 0 ≤ w h + w (-h) + 2 * C * ‖h‖ ^ 2

private theorem nearby (h : SectionNorm B N) (x : Space g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, Weight N K y := by
  obtain ⟨f, w, hf, hw, he⟩ := h.chart x
  obtain ⟨K, hK, hL⟩ := lower hw
  refine ⟨K, hK, ?_⟩
  filter_upwards [hf.eventually_analyticAt, hL,
    eventually_eventually_nhds.mpr ((hw.eventually (by simp)).and he)] with y hy hl hen
  let t := fun u : Space g => y + u
  have ht : Continuous t := continuous_const.add continuous_id
  have ht₀ : Tendsto t (𝓝 0) (𝓝 y) := by simpa [t] using ht.tendsto 0
  refine ⟨f ∘ t, w ∘ t, AnalyticAt.comp (by simpa [t] using hy)
    (analyticAt_const.add analyticAt_id), ?_, ?_⟩
  · filter_upwards [ht₀.eventually hen] with u hu
    exact ⟨hu.1.continuousAt.comp ht.continuousAt, hu.2⟩
  · have ht' : Tendsto (fun z : Space g => -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := Space g)).tendsto 0
    filter_upwards [hl, ht'.eventually hl] with u hu hv
    rw [map_neg, norm_neg] at hv
    simp only [Function.comp_apply, t, add_zero]
    linarith only [hu, hv]

/-- A compact set projecting onto the entire torus. -/
theorem cell (B : Basis g) :
    ∃ D : Set (Space g), IsCompact D ∧ ∀ x, ∃ y ∈ D, ∃ n, y + period B n = x := by
  refine ⟨B '' Icc 0 1, isCompact_Icc.image B.continuous, fun x => ?_⟩
  let u := fun i => Int.fract (B.symm x i)
  refine ⟨B u, ⟨u, ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩,
    fun i => ⌊B.symm x i⌋, ?_⟩
  rw [period, ← map_add, ← B.apply_symm_apply x]
  rw [B.symm_apply_apply]
  congr 1
  funext i
  simp only [Pi.add_apply, u, Int.fract, sub_add_cancel]

private theorem raise {C L : ℝ} {x : Space g} (h : Weight N C x) (hCL : C ≤ L) :
    Weight N L x := by
  obtain ⟨f, w, hf, he, hw⟩ := h
  refine ⟨f, w, hf, he, ?_⟩
  filter_upwards [hw] with u hu
  exact hu.trans (by gcongr)

private theorem uniform (h : SectionNorm B N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Weight N C x := by
  obtain ⟨D, hD, hd⟩ := cell B
  have hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, Weight N C x := by
    refine hD.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, Weight N C x)
      ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro _ _ hs ⟨C, hc, hw⟩
      exact ⟨C, hc, fun x hx => hw x (hs hx)⟩
    · rintro _ _ ⟨C, hc, hw⟩ ⟨L, _, hv⟩
      refine ⟨max C L, hc.trans (le_max_left ..), fun x hx => ?_⟩
      exact hx.elim (fun ha => raise (hw x ha) (le_max_left ..))
        (fun ha => raise (hv x ha) (le_max_right ..))
    · intro x _
      obtain ⟨C, hc, hw⟩ := nearby h x
      exact ⟨{y | Weight N C y}, mem_nhdsWithin_of_mem_nhds hw, C, hc, fun _ hy => hy⟩
  obtain ⟨C, hc, hw⟩ := hp
  refine ⟨C, hc, fun x => ?_⟩
  obtain ⟨y, hy, n, rfl⟩ := hd x
  obtain ⟨f, w, hf, he, hv⟩ := hw y hy
  refine ⟨f, w, hf, ?_, hv⟩
  filter_upwards [he] with u hu
  rw [add_right_comm, h.periodic n]
  exact hu

/-- Opposite points cancel the linear term in the weight. -/
private theorem submean {F : ℂ → ℝ} {a r : ℝ}
    (hi : ContinuousOn F (sphere 0 |r|))
    (hle : ∀ z ∈ sphere (0 : ℂ) |r|, 2 * a ≤ F z + F (-z)) :
    a ≤ Real.circleAverage F 0 r := by
  have hi' : ContinuousOn (fun z => F (-z)) (sphere 0 |r|) :=
    hi.comp continuous_neg.continuousOn (by intro z hz; simpa using hz)
  have he : Real.circleAverage (fun z => F (-z)) 0 r = Real.circleAverage F 0 r := by
    rw [← Real.circleAverage_neg_radius (f := F)]
    simp [Real.circleAverage, circleMap]
  have h := Real.circleAverage_mono (circleIntegrable_const (2 * a) 0 r)
    (hi.circleIntegrable'.add hi'.circleIntegrable') hle
  rw [Real.circleAverage_const, Real.circleAverage_add hi.circleIntegrable'
    hi'.circleIntegrable', he] at h
  linarith

private theorem line {C : ℝ} (hc : 0 ≤ C) {x : Space g} (hx : 0 < N x)
    (h : Weight N C x) (v : Space g) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log (N x) + C * square x ≤
      Real.circleAverage (fun z : ℂ =>
        Real.log (N (x + z • v)) + C * square (x + z • v)) 0 r := by
  obtain ⟨f, w, hf, he, hw⟩ := h
  let t := fun z : ℂ => z • v
  let F := f ∘ t
  let G := fun z : ℂ => w (t z) + C * square (x + t z)
  have ht : Continuous t := by unfold t; fun_prop
  have ht₀ : Tendsto t (𝓝 0) (𝓝 0) := by simpa [t] using ht.tendsto 0
  have ha : AnalyticAt ℂ F 0 := AnalyticAt.comp (by simpa [t] using hf)
    (analyticAt_id.smul analyticAt_const)
  have hn : F 0 ≠ 0 := by
    intro hz
    have he₀ := he.self_of_nhds.2
    simp [F, t] at hz
    simp [hz] at he₀
    exact hx.ne' he₀
  have hk : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ F z ∧ F z ≠ 0 ∧ ContinuousAt G z ∧
      Real.log (N (x + t z)) + C * square (x + t z) = Real.log ‖F z‖ + G z ∧
      2 * G 0 ≤ G z + G (-z) := by
    filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually_ne hn,
      ht₀.eventually he, ht₀.eventually hw] with z hz hz' he' hw'
    refine ⟨hz, hz', (he'.1.comp ht.continuousAt).add ?_, ?_, ?_⟩
    · unfold t square
      fun_prop
    · change _ = Real.log ‖f (t z)‖ + _
      change f (t z) ≠ 0 at hz'
      rw [he'.2, Real.log_mul (norm_ne_zero_iff.mpr hz') (Real.exp_pos _).ne', Real.log_exp]
      unfold G
      ring
    · have hl := mul_le_mul_of_nonneg_left (quadratic x (t z)) hc
      have hn' : t (-z) = -t z := neg_smul z v
      have ht' : t 0 = 0 := zero_smul _ _
      simp only [G, hn', ht', add_zero, ← sub_eq_add_neg]
      linarith only [hw', hl]
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhds_iff.mp hk
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hs := closedBall_subset_ball (x := (0 : ℂ)) (by rw [abs_of_pos hr.1]; exact hr.2 : |r| < ρ)
  have ha' : AnalyticOnNhd ℂ F (closedBall 0 |r|) := fun _ hz => (hρ' (hs hz)).1
  have hn' : ∀ z ∈ closedBall 0 |r|, F z ≠ 0 := fun _ hz => (hρ' (hs hz)).2.1
  have hi : ContinuousOn (fun z => Real.log ‖F z‖) (sphere 0 |r|) :=
    (ha'.continuousOn.norm.log fun z hz => norm_ne_zero_iff.mpr (hn' z hz)).mono
      sphere_subset_closedBall
  have hg : ContinuousOn G (sphere 0 |r|) := fun z hz =>
    (hρ' (hs (sphere_subset_closedBall hz))).2.2.1.continuousWithinAt
  have hl := submean (a := G 0) hg fun z hz => (hρ' (hs (sphere_subset_closedBall hz))).2.2.2.2
  have he₀ := hk.self_of_nhds.2.2.2.1
  simp only [t, zero_smul, add_zero] at he₀
  rw [he₀]
  refine (add_le_add le_rfl hl).trans_eq ?_
  symm
  refine (Real.circleAverage_congr_sphere (f₂ := fun z => Real.log ‖F z‖ + G z)
    fun _ hz => (hρ' (hs (sphere_subset_closedBall hz))).2.2.2.1).trans ?_
  rw [Real.circleAverage_fun_add hi.circleIntegrable' hg.circleIntegrable',
    ha'.circleAverage_log_norm_of_ne_zero hn']

/-- A metric normalized to have section norm at most one supplies
all the analytic depth conditions of the trace bound. -/
theorem depth (h : SectionNorm B N) (hn : ∀ z, N z ≤ 1) :
    Depth B {z | 0 < N z} (fun z => -Real.log (N z)) := by
  have ht : ContinuousOn (fun z => Real.log (N z)) {z | 0 < N z} :=
    h.continuous.continuousOn.log fun _ hx => ne_of_gt hx
  refine ⟨isOpen_lt continuous_const h.continuous, ?_, ?_, ?_, ht.neg, ?_, ?_⟩
  · intro n x
    simp only [mem_ofPred, h.periodic n x]
  · intro n x _
    rw [h.periodic n x]
  · intro x hx
    exact neg_nonneg.mpr (Real.log_nonpos (h.nonneg x) (hn x))
  · intro r
    have he : {x | x ∈ {z | 0 < N z} ∧ -Real.log (N x) ≤ r} =
        {x | Real.exp (-r) ≤ N x} := by
      ext x
      simp only [mem_ofPred]
      constructor
      · rintro ⟨hx, hl⟩
        exact (Real.le_log_iff_exp_le hx).mp (by linarith)
      · intro hl
        have hp := (Real.exp_pos _).trans_le hl
        exact ⟨hp, by linarith only [(Real.le_log_iff_exp_le hp).mpr hl]⟩
    rw [he]
    exact isClosed_le continuous_const h.continuous
  · obtain ⟨C, hc, hC⟩ := uniform h
    refine ⟨C, hc, ?_⟩
    simp only [neg_neg]
    have hs : Continuous (fun z : Space g => C * square z) := by unfold square; fun_prop
    exact ⟨(ht.add hs.continuousOn).upperSemicontinuousOn,
      fun x hx => line hc hx (hC x)⟩

end SectionNorm
end
end SectionConjecture.LogBound.Trace
