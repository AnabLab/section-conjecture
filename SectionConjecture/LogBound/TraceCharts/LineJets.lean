import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Line jets of holomorphic sheets

Trmark 463–472, for `hb` of `SignedSamples.fibre_of_gates`. A step of a moving gate
(`MovingGates.step`, openai/math's `Jet.step` with `normalize = true`) reads the frames through
openai/math's `Jet.cut`: the Taylor expansion `Jet.slide` of a complex point `x` of the torsor
along the line `w = x(w) + δ z` with the base held fixed, at the scale `δ` of the step.

Let a holomorphic family of complex points `q t` pass through `x` and move along that line
(`LineSheet`): the base stays fixed and the line coordinate is `x(w) + t`. The slide is then
the Taylor series of the family at `t = 0`, rescaled by `δ` (`LineSheet.slide_eq`,
`LineSheet.coeff_slide`). If an element of the torsor is bounded by `M` on the sheet over the
line disk of radius `r`, its normalized order-`j` coefficient is at most `M (‖δ‖ / r) ^ j`
(`LineSheet.norm_coeff_slide_le`), and the same holds for the cuts of a frame entry with the
weights `‖σ c‖` of its algebraic coefficients (`LineSheet.norm_coeff_cut_le`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric Filter Topology PowerSeries OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds

/-- **Cauchy's estimate on an open disk.** A function holomorphic on the disk of radius `r`
about `0` and bounded by `M` there has Taylor coefficients at most `M / r ^ n`. -/
theorem norm_coeff_taylorSeries_le_of_ball {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hM : ∀ t ∈ ball (0 : ℂ) r, ‖f t‖ ≤ M) (n : ℕ) :
    ‖coeff n (taylorSeries 0 f)‖ ≤ M / r ^ n := by
  have hs : ∀ s ∈ Set.Ioo 0 r, ‖coeff n (taylorSeries 0 f)‖ * s ^ n ≤ M := by
    rintro s ⟨hs0, hsr⟩
    have hd : DiffContOnCl ℂ f (ball 0 s) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hs0.ne']
      exact hf.mono (closedBall_subset_ball hsr)
    have h := norm_coeff_taylorSeries_le hs0 hd
      (fun t ht => hM t (closedBall_subset_ball hsr (sphere_subset_closedBall ht))) n
    rwa [le_div_iff₀ (by positivity)] at h
  have hc : IsClosed {s : ℝ | ‖coeff n (taylorSeries 0 f)‖ * s ^ n ≤ M} :=
    isClosed_le (by fun_prop) continuous_const
  have hr' : r ∈ closure (Set.Ioo 0 r) := by
    rw [closure_Ioo hr.ne]
    exact ⟨hr.le, le_rfl⟩
  rw [le_div_iff₀ (by positivity)]
  exact hc.closure_subset_iff.mpr hs hr'

variable {A G : Type} [CommRing A] [Group G] (D : PuncturedLineData A) (F : Torsor D.B G)

/-- A holomorphic family of complex points `q t` of the torsor through `x`, moving along the
line of `x`: near `t = 0` the base stays fixed and the line coordinate is `x(w) + t`. -/
structure LineSheet (x : F →+* ℂ) (q : ℂ → F →+* ℂ) : Prop where
  analyticAt (a : F) : AnalyticAt ℂ (fun t => q t a) 0
  zero (a : F) : q 0 a = x a
  base (i : A) : ∀ᶠ t in 𝓝 0, q t (Jet.origin D F i) = x (Jet.origin D F i)
  line : ∀ᶠ t in 𝓝 0, q t (Jet.coord D F) = x (Jet.coord D F) + t

namespace LineSheet

variable {D F} {x : F →+* ℂ} {q : ℂ → F →+* ℂ}

/-- **The slide at unit scale is the Taylor series of the sheet.** -/
theorem slide_eq (h : LineSheet D F x q) (a : F) :
    Jet.slide D F x 1 a = taylorSeries 0 fun t => q t a := by
  let T : F →+* PowerSeries ℂ := (taylorSeriesHom 0).toRingHom.comp
    ((RingHom.pi fun t : ℂ => q t).codRestrict (analyticAtSubalgebra 0) h.analyticAt)
  have hT : Jet.IsSlide D F x 1 T := by
    constructor
    · intro b
      change constantCoeff (taylorSeries 0 fun t => q t b) = x b
      rw [constantCoeff_taylorSeries, h.zero]
    · intro i
      change taylorSeries 0 (fun t => q t (Jet.origin D F i)) = _
      rw [taylorSeries_congr (h.base i), taylorSeries_const]
    · change taylorSeries 0 (fun t => q t (Jet.coord D F)) = _
      rw [taylorSeries_congr h.line, taylorSeries_fun_add (by fun_prop) (by fun_prop),
        taylorSeries_const, taylorSeries_fun_id]
      simp
  rw [← hT.eq_slide]
  rfl

/-- **The normalized coefficients of the slide.** At scale `δ` the order-`n` coefficient is
`δ ^ n` times the Taylor coefficient of the sheet. -/
theorem coeff_slide (h : LineSheet D F x q) (δ : ℂ) (a : F) (n : ℕ) :
    coeff n (Jet.slide D F x δ a) = δ ^ n * coeff n (taylorSeries 0 fun t => q t a) := by
  rw [Jet.slide_rescale, RingHom.comp_apply, coeff_rescale, h.slide_eq]

/-- **The line-jet bound.** If `a` is bounded by `M` on the sheet over the line disk of radius
`r`, the order-`n` coefficient of its slide at scale `δ` is at most `M (‖δ‖ / r) ^ n`. -/
theorem norm_coeff_slide_le (h : LineSheet D F x q) {a : F} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ (fun t => q t a) (ball 0 r))
    (hM : ∀ t ∈ ball (0 : ℂ) r, ‖q t a‖ ≤ M) (δ : ℂ) (n : ℕ) :
    ‖coeff n (Jet.slide D F x δ a)‖ ≤ M * (‖δ‖ / r) ^ n := by
  rw [h.coeff_slide, norm_mul, norm_pow]
  calc ‖δ‖ ^ n * ‖coeff n (taylorSeries 0 fun t => q t a)‖ ≤ ‖δ‖ ^ n * (M / r ^ n) :=
        mul_le_mul_of_nonneg_left (norm_coeff_taylorSeries_le_of_ball hr hd hM n)
          (by positivity)
    _ = M * (‖δ‖ / r) ^ n := by rw [div_pow]; ring

/-- **The line-jet bound for a cut.** The order-`n` coefficient of the cut of a frame entry
`v`, with algebraic coefficients evaluated by `σ`, is at most
`(∑ ‖σ c‖) M (‖δ‖ / r) ^ n` when every function of `v` is bounded by `M` on the sheet over the
line disk of radius `r`. -/
theorem norm_coeff_cut_le (h : LineSheet D F x q) (σ : qbar →+* ℂ) (v : List (qbar × F))
    {r M : ℝ} (hr : 0 < r) (hd : ∀ p ∈ v, DifferentiableOn ℂ (fun t => q t p.2) (ball 0 r))
    (hM : ∀ p ∈ v, ∀ t ∈ ball (0 : ℂ) r, ‖q t p.2‖ ≤ M) (δ : ℂ) (n : ℕ) :
    ‖coeff n (Jet.cut D F σ x δ v)‖ ≤ (v.map fun p => ‖σ p.1‖).sum * M * (‖δ‖ / r) ^ n := by
  induction v with
  | nil => simp [Jet.cut, Jet.price]
  | cons p v ih =>
    have e : Jet.cut D F σ x δ (p :: v) =
        PowerSeries.C (σ p.1) * Jet.slide D F x δ p.2 + Jet.cut D F σ x δ v := by
      simp [Jet.cut, Jet.price]
    have hp := h.norm_coeff_slide_le hr (hd p (by simp)) (hM p (by simp)) δ n
    have hv := ih (fun p' hp' => hd p' (List.mem_cons_of_mem _ hp'))
      (fun p' hp' => hM p' (List.mem_cons_of_mem _ hp'))
    rw [e, map_add, coeff_C_mul, List.map_cons, List.sum_cons]
    calc ‖σ p.1 * coeff n (Jet.slide D F x δ p.2) + coeff n (Jet.cut D F σ x δ v)‖
        ≤ ‖σ p.1‖ * ‖coeff n (Jet.slide D F x δ p.2)‖ + ‖coeff n (Jet.cut D F σ x δ v)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖σ p.1‖ * (M * (‖δ‖ / r) ^ n) + (v.map fun p => ‖σ p.1‖).sum * M * (‖δ‖ / r) ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) hv
      _ = _ := by ring

end LineSheet

end
end SectionConjecture.LogBound.TraceCharts
