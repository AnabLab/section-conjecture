import SectionConjecture.LogBound.PlaneAnchor.BoxReading
import SectionConjecture.LogBound.PlaneAnchor.FaceCrossing
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Removing the logarithm of time from a crossing

Write the equation of the collar as u v = w h, where h is a unit.
For fixed small nonzero endpoints a and b, choose a logarithm of
h/(ab) at one face point and continue it locally. The crossing increment
is then 2πi τ plus this logarithm, with exp(2πi τ) = w. Only the first
term is removed. The finite logarithm of the smoothing unit remains in
the regular part.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set Filter Metric Topology MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {ι : Type} [Fintype ι] {f : (ι → ℂ) × ℂ × ℂ → ℂ}

/-- The central value of the smoothing unit in the equation
`F₀ + w F₁ + w² G = d (u v - w h)`, evaluated along the moving origin. -/
theorem smoothing_first_jet {x : ℂ → ℂ × ℂ} {F₀ : ℂ × ℂ → ℂ} {f g d h : ℂ → ℂ}
    (hx : DifferentiableAt ℂ x 0) (hF : DifferentiableAt ℂ F₀ (x 0))
    (crit : fderiv ℂ F₀ (x 0) = 0)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hd : ContinuousAt d 0) (hh : ContinuousAt h 0) (hn : d 0 ≠ 0)
    (he : ∀ᶠ w in 𝓝 (0 : ℂ),
      F₀ (x w) + w * f w + w ^ 2 * g w = d w * (0 - w * h w)) :
    h 0 = -f 0 / d 0 := by
  have h₀ : HasDerivAt (F₀ ∘ x) 0 0 := by
    simpa [crit] using
      hF.hasFDerivAt.comp_hasDerivAt 0 hx.hasDerivAt
  let k := fun w : ℂ => -(d w * h w) - f w - w * g w
  have ck : ContinuousAt k 0 :=
    (((hd.mul hh).neg).sub hf).sub (continuousAt_id.mul hg)
  have hk : HasDerivAt (fun w => w * k w) (k 0) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine (ck.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hw]
  have e : k 0 = 0 := hk.unique (h₀.congr_of_eventuallyEq (by
    filter_upwards [he] with w hw
    unfold k
    simp only [Function.comp_apply]
    linear_combination -hw))
  simp only [k, zero_mul, sub_zero] at e
  apply (eq_div_iff hn).mpr
  linear_combination -e

/-- Continue a chosen logarithm, retaining the prescribed value at the face. -/
theorem log_unit {h : X → ℂ} (hh : AnalyticAt ℂ h x) {c : ℂ} (hc : Complex.exp c = h x) :
    ∃ l : X → ℂ, AnalyticAt ℂ l x ∧ l x = c ∧ ∀ᶠ y in 𝓝 x, Complex.exp (l y) = h y := by
  have hn : h x ≠ 0 := hc ▸ Complex.exp_ne_zero c
  refine ⟨fun y => c + Complex.log (h y / h x), ?_, by simp [div_self hn], ?_⟩
  · exact analyticAt_const.add ((hh.div_const (c := h x)).clog (by simp [div_self hn]))
  · filter_upwards [hh.continuousAt.eventually_ne hn] with y hy
    rw [Complex.exp_add, hc, Complex.exp_log (div_ne_zero hy hn)]
    field_simp

/-- One turn of the logarithm. -/
def spin : ℂ := 2 * Real.pi * Complex.I

namespace Split

variable (D : Split f) {p : ι → ℂ} {a b : ℂ}

/-- The coefficient multiplying τ is the positive waist integral. -/
def slope (p : ι → ℂ) (q : ℂ) : ℂ := spin * D.A (p, q)

/-- The finite part for logarithmic increment 2πi τ + l on u v = a b e. -/
def finitePart (p : ι → ℂ) (a b e l : ℂ) : ℂ :=
  l * D.A (p, a * b * e) + D.Q (p, a * e, b) - D.Q (p, a, b * e)

/-- At zero time only the axis endpoints and the finite logarithm remain. -/
theorem finitePart_zero (l : ℂ) :
    D.finitePart p a b 0 l = l * D.A (p, 0) + D.Q (p, 0, b) - D.Q (p, a, 0) := by
  simp [finitePart]

/-- Splitting a crossing uses the actual waist at its starting point. -/
theorem decompose (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r)
    {τ l e : ℂ} (he : Complex.exp (spin * τ + l) = e) (he' : ‖e‖ ≤ 1) :
    reading f p a b (spin * τ + l) =
      D.finitePart p a b e l + τ * D.slope p (a * b * e) ∧
    reading f p a (b * e) spin = D.slope p (a * b * e) := by
  have hl : (spin * τ + l).re ≤ 0 :=
    Real.exp_le_one_iff.mp (by rw [← Complex.norm_exp, he]; exact he')
  have hbe : ‖b * e‖ < D.r := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) he').trans_lt hb
  constructor
  · rw [D.read hp ha hb hl, he, finitePart, slope]
    ring
  · rw [slope, spin, D.waist hp ha hbe, mul_assoc a b]

/-- The endpoint and logarithmic coefficient formulas extend jointly across the face. -/
theorem analytic_parts {P : X → ι → ℂ} (hP : AnalyticAt ℂ P x) (hp : ‖P x‖ < D.r)
    (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r)
    {e l : X → ℂ} (he : AnalyticAt ℂ e x) (he0 : e x = 0) (hl : AnalyticAt ℂ l x) :
    AnalyticAt ℂ (fun y => D.finitePart (P y) a b (e y) (l y)) x ∧
    AnalyticAt ℂ (fun y => D.slope (P y) (a * b * e y)) x := by
  have h0 : ‖(0 : ℂ)‖ < D.r := by simpa using D.pos
  have hA : AnalyticAt ℂ D.A (P x, a * b * e x) := by
    simpa [he0] using D.coeff _ (D.inside hp h0 h0)
  have hQ : AnalyticAt ℂ D.Q (P x, a * e x, b) := by
    rw [he0, mul_zero]
    exact D.prim _ (D.inside hp h0 hb)
  have hR : AnalyticAt ℂ D.Q (P x, a, b * e x) := by
    rw [he0, mul_zero]
    exact D.prim _ (D.inside hp ha h0)
  have hc : AnalyticAt ℂ (fun y => D.A (P y, a * b * e y)) x :=
    hA.comp (f := fun y => (P y, a * b * e y)) (hP.prod (analyticAt_const.mul he))
  have hq : AnalyticAt ℂ (fun y => D.Q (P y, a * e y, b)) x :=
    hQ.comp (f := fun y => (P y, a * e y, b))
      (hP.prod ((analyticAt_const.mul he).prod analyticAt_const))
  have hr : AnalyticAt ℂ (fun y => D.Q (P y, a, b * e y)) x :=
    hR.comp (f := fun y => (P y, a, b * e y))
      (hP.prod (analyticAt_const.prod (analyticAt_const.mul he)))
  exact ⟨((hl.mul hc).add hq).sub hr, analyticAt_const.mul hc⟩

/-- For u v = w h and a chosen value of log(h/(ab)) on the face,
obtain both readings on every nearby logarithmic sheet. -/
theorem smoothing {P : X → ι → ℂ} (hP : AnalyticAt ℂ P x) (hp : ‖P x‖ < D.r)
    (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r)
    {w h : X → ℂ} (hw : AnalyticAt ℂ w x) (hw0 : w x = 0) (hh : AnalyticAt ℂ h x)
    {l : X → ℂ} (hl : AnalyticAt ℂ l x)
    (hl' : ∀ᶠ y in 𝓝 x, Complex.exp (l y) = h y / (a * b)) :
      let e := fun y => w y * (h y / (a * b))
      AnalyticAt ℂ (fun y => D.finitePart (P y) a b (e y) (l y)) x ∧
      AnalyticAt ℂ (fun y => D.slope (P y) (a * b * e y)) x ∧
      ∀ᶠ y in 𝓝 x, ∀ τ : ℂ, Complex.exp (spin * τ) = w y →
        Complex.exp (spin * τ + l y) = e y ∧
        reading f (P y) a b (spin * τ + l y) =
          D.finitePart (P y) a b (e y) (l y) + τ * D.slope (P y) (a * b * e y) ∧
        reading f (P y) a (b * e y) spin = D.slope (P y) (a * b * e y) := by
  let e := fun y => w y * (h y / (a * b))
  have he : AnalyticAt ℂ e x := hw.mul hh.div_const
  have he0 : e x = 0 := by simp [e, hw0]
  obtain ⟨hu, hv⟩ := D.analytic_parts hP hp ha hb he he0 hl
  refine ⟨hu, hv, ?_⟩
  have hsmall : ∀ᶠ y in 𝓝 x, ‖e y‖ < 1 :=
    he.continuousAt.norm.eventually (gt_mem_nhds (by simp [he0]))
  filter_upwards [hl', hsmall, hP.continuousAt.norm.eventually (gt_mem_nhds hp)]
    with y hy hs hpy
  intro τ hτ
  have eq : Complex.exp (spin * τ + l y) = e y := by rw [Complex.exp_add, hτ, hy]
  exact ⟨eq, D.decompose hpy ha hb eq hs.le⟩

end Split
end SectionConjecture.LogBound.PlaneAnchor.Node
