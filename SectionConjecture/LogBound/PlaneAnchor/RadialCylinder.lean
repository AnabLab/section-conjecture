import SectionConjecture.LogBound.PlaneAnchor.SmoothCylinder
import SectionConjecture.LogBound.PlaneAnchor.CentralCylinder

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter
open scoped unitInterval Topology

/-- A cutoff in time, zero up to time one half and one at time one. -/
private noncomputable def cut (t : I) : ℝ := max 0 (2 * (t : ℝ) - 1)

private noncomputable def scale (L : I → ℂ) (t : I) : ℝ := Real.exp ((L t).re / 2)

/-- The modulus of the first coordinate on the lower half near the central fibre. -/
private noncomputable def modulus (L : I → ℂ) (t : I) (s : ℝ) : ℝ :=
  scale L t + (1 - scale L t) * (1 - 2 * s)

private noncomputable def low (L : I → ℂ) (t : I) (s : ℝ) : ℝ :=
  (1 - cut t) * (Real.log (modulus L t s) / (L t).re) + cut t * s

private noncomputable def rad (L : I → ℂ) (t : I) (v : ℝ) : ℝ :=
  low L t (min v (1 / 2)) - low L t (min (1 - v) (1 / 2)) + 1 / 2

private noncomputable def par (L : I → ℂ) (t v : I) : I :=
  if t = 0 then v else Set.projIcc (0 : ℝ) 1 zero_le_one (rad L t v)

private noncomputable def amp (L : I → ℂ) (q : I × I) : ℂ :=
  if q.1 = 0 then ((max (1 - 2 * (q.2 : ℝ)) 0 : ℝ) : ℂ)
  else Complex.exp ((par L q.1 q.2 : ℝ) * L q.1)

private lemma cut_one : cut 1 = 1 := by norm_num [cut]

private lemma cut_eq_zero {t : I} (h : (t : ℝ) ≤ 1 / 2) : cut t = 0 :=
  max_eq_left (by linarith)

private lemma scale_le_one {L : I → ℂ} {t : I} (h : (L t).re < 0) : scale L t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

private lemma modulus_pos {L : I → ℂ} {t : I} {s : ℝ} (h : (L t).re < 0) (hs : s ≤ 1 / 2) :
    0 < modulus L t s :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg (by linarith [scale_le_one h]) (by linarith))

private lemma low_zero (L : I → ℂ) (t : I) : low L t 0 = 0 := by
  simp [low, modulus]

private lemma low_half {L : I → ℂ} {t : I} (h : (L t).re ≠ 0) : low L t (1 / 2) = 1 / 2 := by
  have hm : modulus L t (1 / 2) = scale L t := by simp [modulus]
  rw [low, hm, scale, Real.log_exp]
  field_simp
  ring

/-- Without cutoff, the lower parameter lies in the lower half. -/
private lemma log_div_mem {L : I → ℂ} {t : I} {s : ℝ} (h : (L t).re < 0) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 2) :
    0 ≤ Real.log (modulus L t s) / (L t).re ∧ Real.log (modulus L t s) / (L t).re ≤ 1 / 2 := by
  have hp := modulus_pos h hs
  have h1 : modulus L t s ≤ 1 := by
    have := scale_le_one h
    have : (1 - scale L t) * (1 - 2 * s) ≤ (1 - scale L t) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    unfold modulus; linarith
  have h2 : scale L t ≤ modulus L t s := by
    unfold modulus
    linarith [mul_nonneg (by linarith [scale_le_one h] : 0 ≤ 1 - scale L t)
      (by linarith : (0 : ℝ) ≤ 1 - 2 * s)]
  have hl : Real.log (modulus L t s) ≤ 0 := Real.log_nonpos hp.le h1
  have hl' : (L t).re / 2 ≤ Real.log (modulus L t s) := by
    rw [← Real.log_exp ((L t).re / 2)]
    exact Real.log_le_log (Real.exp_pos _) h2
  refine ⟨div_nonneg_of_nonpos hl h.le, ?_⟩
  rw [div_le_iff_of_neg h]
  linarith

private lemma low_mem {L : I → ℂ} {t : I} {s : ℝ} (h : (L t).re < 0) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 2) : 0 ≤ low L t s ∧ low L t s ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := log_div_mem h hs0 hs
  have c0 : 0 ≤ cut t := le_max_left _ _
  have c1 : cut t ≤ 1 := max_le zero_le_one (by linarith [t.2.2])
  unfold low
  constructor <;> nlinarith

private lemma rad_symm (L : I → ℂ) (t : I) (v : ℝ) : rad L t (1 - v) = 1 - rad L t v := by
  unfold rad
  rw [sub_sub_cancel]
  ring

private lemma rad_mem {L : I → ℂ} {t : I} (h : (L t).re < 0) (v : I) :
    rad L t v ∈ Set.Icc (0 : ℝ) 1 := by
  have hv0 : (0 : ℝ) ≤ v := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  have a := low_mem h (le_min hv0 (by norm_num)) (min_le_right (v : ℝ) (1 / 2))
  have b := low_mem h (le_min (by linarith) (by norm_num)) (min_le_right (1 - (v : ℝ)) (1 / 2))
  unfold rad
  constructor <;> linarith [a.1, a.2, b.1, b.2]

private lemma par_val {L : I → ℂ} {t : I} (ht : t ≠ 0) (h : (L t).re < 0) (v : I) :
    (par L t v : ℝ) = rad L t v := by
  simp only [par, ht, ite_false, Set.projIcc_of_mem _ (rad_mem h v)]

private lemma par_symm {L : I → ℂ} (hn : ∀ t, 0 < t → (L t).re < 0) (t v : I) :
    (par L t (σ v) : ℝ) = 1 - par L t v := by
  by_cases ht : t = 0
  · simp [par, ht, unitInterval.coe_symm_eq]
  · have h := hn t (unitInterval.pos_iff_ne_zero.mpr ht)
    rw [par_val ht h, par_val ht h, unitInterval.coe_symm_eq, rad_symm]

private lemma continuousOn_low {L : I → ℂ} (hc : ContinuousOn L (Set.Ioi (0 : I)))
    (hn : ∀ t, 0 < t → (L t).re < 0) {g : I × I → ℝ} (hg : Continuous g)
    (hg2 : ∀ q, g q ≤ 1 / 2) :
    ContinuousOn (fun q : I × I => low L q.1 (g q)) {q | 0 < q.1} := by
  have hL : ContinuousOn (fun q : I × I => (L q.1).re) {q | 0 < q.1} :=
    Complex.continuous_re.comp_continuousOn
      (hc.comp continuous_fst.continuousOn (fun q hq => hq))
  have hcut : Continuous (fun q : I × I => cut q.1) :=
    continuous_const.max ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
  have hδ : ContinuousOn (fun q : I × I => scale L q.1) {q | 0 < q.1} :=
    Real.continuous_exp.comp_continuousOn (hL.div_const 2)
  have hm : ContinuousOn (fun q : I × I => modulus L q.1 (g q)) {q | 0 < q.1} :=
    hδ.add ((continuousOn_const.sub hδ).mul
      (continuous_const.sub (continuous_const.mul hg)).continuousOn)
  refine ((continuousOn_const.sub hcut.continuousOn).mul ((hm.log ?_).div hL ?_)).add
    (hcut.continuousOn.mul hg.continuousOn)
  · intro q hq
    exact (modulus_pos (hn _ hq) (hg2 q)).ne'
  · intro q hq
    exact (hn _ hq).ne

private lemma continuousOn_par {L : I → ℂ} (hc : ContinuousOn L (Set.Ioi (0 : I)))
    (hn : ∀ t, 0 < t → (L t).re < 0) :
    ContinuousOn (fun q : I × I => par L q.1 q.2) {q | 0 < q.1} := by
  have h1 := continuousOn_low hc hn
    (show Continuous (fun q : I × I => min (q.2 : ℝ) (1 / 2)) by fun_prop)
    (fun q => min_le_right _ _)
  have h2 := continuousOn_low hc hn
    (show Continuous (fun q : I × I => min (1 - (q.2 : ℝ)) (1 / 2)) by fun_prop)
    (fun q => min_le_right _ _)
  have hr : ContinuousOn (fun q : I × I => rad L q.1 q.2) {q | 0 < q.1} :=
    (h1.sub h2).add continuousOn_const
  have hp : ContinuousOn
      (fun q : I × I => (Set.projIcc (0 : ℝ) 1 zero_le_one (rad L q.1 q.2) : I)) {q | 0 < q.1} :=
    continuous_projIcc.comp_continuousOn hr
  refine hp.congr fun q hq => ?_
  simp [par, ne_of_gt (show 0 < q.1 from hq)]

private lemma amp_pos {L : I → ℂ} {q : I × I} (h : q.1 ≠ 0) :
    amp L q = Complex.exp ((par L q.1 q.2 : ℝ) * L q.1) := by
  simp [amp, h]

/-- Near the central fibre the first coordinate is bounded by the radial profile. -/
private lemma norm_amp_le {L : I → ℂ} {q : I × I} (h0 : q.1 ≠ 0) (hR : (L q.1).re < 0)
    (hc : cut q.1 = 0) : ‖amp L q‖ ≤ scale L q.1 + max (1 - 2 * (q.2 : ℝ)) 0 := by
  rw [amp_pos h0, Complex.norm_exp, Complex.re_ofReal_mul, par_val h0 hR]
  have hv0 : (0 : ℝ) ≤ q.2 := q.2.2.1
  have hv1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
  have hδ : 0 ≤ scale L q.1 := (Real.exp_pos _).le
  rcases le_total (q.2 : ℝ) (1 / 2) with hv | hv
  · have hr : rad L q.1 q.2 = Real.log (modulus L q.1 q.2) / (L q.1).re := by
      rw [rad, min_eq_left hv, min_eq_right (by linarith), low_half hR.ne, low, hc]
      ring
    rw [hr, div_mul_cancel₀ _ hR.ne, Real.exp_log (modulus_pos hR hv), modulus]
    have : (1 - scale L q.1) * (1 - 2 * q.2) ≤ 1 - 2 * q.2 := by
      nlinarith [scale_le_one hR]
    linarith [le_max_left (1 - 2 * (q.2 : ℝ)) 0]
  · have hl := low_mem hR (le_min (by linarith) (by norm_num))
      (min_le_right (1 - (q.2 : ℝ)) (1 / 2))
    have hr : 1 / 2 ≤ rad L q.1 q.2 := by
      rw [rad, min_eq_right hv, low_half hR.ne]
      linarith [hl.2]
    have : Real.exp (rad L q.1 q.2 * (L q.1).re) ≤ scale L q.1 :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [le_max_right (1 - 2 * (q.2 : ℝ)) 0]

/-- On the open lower half the first coordinate is the modulus times a phase. -/
private lemma amp_lower {L : I → ℂ} {q : I × I} (h0 : q.1 ≠ 0) (hR : (L q.1).re < 0)
    (hc : cut q.1 = 0) (hv : (q.2 : ℝ) ≤ 1 / 2) :
    amp L q = (modulus L q.1 q.2 : ℂ) * Complex.exp
      (((Real.log (modulus L q.1 q.2) / (L q.1).re * (L q.1).im : ℝ) : ℂ) * Complex.I) := by
  have hv0 : (0 : ℝ) ≤ q.2 := q.2.2.1
  have hr : rad L q.1 q.2 = Real.log (modulus L q.1 q.2) / (L q.1).re := by
    rw [rad, min_eq_left hv, min_eq_right (by linarith), low_half hR.ne, low, hc]
    ring
  rw [amp_pos h0, par_val h0 hR, hr]
  set w := Real.log (modulus L q.1 q.2) / (L q.1).re
  have hw : (w : ℂ) * L q.1 =
      ((Real.log (modulus L q.1 q.2) : ℝ) : ℂ) + ((w * (L q.1).im : ℝ) : ℂ) * Complex.I := by
    have e : w * (L q.1).re = Real.log (modulus L q.1 q.2) := div_mul_cancel₀ _ hR.ne
    apply Complex.ext <;> simp [← e]
  rw [hw, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (modulus_pos hR hv)]

private lemma tendsto_amp {L : I → ℂ} (hn : ∀ t, 0 < t → (L t).re < 0)
    (hr : Tendsto (fun t => (L t).re) (𝓝[>] (0 : I)) atBot)
    (hi : ∃ y : ℝ, Tendsto (fun t => (L t).im) (𝓝[>] (0 : I)) (𝓝 y)) (v0 : I) :
    Tendsto (amp L) (𝓝[>] (0 : I) ×ˢ 𝓝 v0) (𝓝 ((max (1 - 2 * (v0 : ℝ)) 0 : ℝ) : ℂ)) := by
  obtain ⟨y, hy⟩ := hi
  set l := 𝓝[>] (0 : I) ×ˢ 𝓝 v0
  have hR : Tendsto (fun q : I × I => (L q.1).re) l atBot := hr.comp tendsto_fst
  have hpos : ∀ᶠ q in l, 0 < q.1 := tendsto_fst.eventually eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ q in l, (q.1 : ℝ) < 1 / 2 := by
    have hcv : Continuous (fun t : I => (t : ℝ)) := continuous_subtype_val
    have h0 : ∀ᶠ t : I in 𝓝[>] (0 : I), (t : ℝ) < 1 / 2 := nhdsWithin_le_nhds
      ((hcv.tendsto (0 : I)).eventually (gt_mem_nhds (by norm_num : ((0 : I) : ℝ) < 1 / 2)))
    exact tendsto_fst.eventually h0
  have hδ : Tendsto (fun q : I × I => scale L q.1) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hR.atBot_div_const two_pos)
  have hv : Tendsto (fun q : I × I => (q.2 : ℝ)) l (𝓝 v0) :=
    (continuous_subtype_val.tendsto v0).comp tendsto_snd
  have hgood : ∀ᶠ q in l, q.1 ≠ 0 ∧ (L q.1).re < 0 ∧ cut q.1 = 0 := by
    filter_upwards [hpos, hsmall] with q h1 h2
    exact ⟨ne_of_gt h1, hn _ h1, cut_eq_zero h2.le⟩
  rcases lt_or_ge (v0 : ℝ) (1 / 2) with hv0 | hv0
  · have hm : Tendsto (fun q : I × I => modulus L q.1 q.2) l (𝓝 (1 - 2 * (v0 : ℝ))) := by
      have := hδ.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hv)))
      simpa [modulus] using this
    have hw : Tendsto (fun q : I × I =>
        Real.log (modulus L q.1 q.2) / (L q.1).re * (L q.1).im) l (𝓝 0) := by
      have := ((hm.log (by linarith)).div_atBot hR).mul (hy.comp tendsto_fst)
      simpa using this
    have he : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) := by fun_prop
    have hlim := ((Complex.continuous_ofReal.tendsto _).comp hm).mul ((he.tendsto 0).comp hw)
    have hev : ∀ᶠ q in l, amp L q = (modulus L q.1 q.2 : ℂ) * Complex.exp
        (((Real.log (modulus L q.1 q.2) / (L q.1).re * (L q.1).im : ℝ) : ℂ) * Complex.I) := by
      have hlow : ∀ᶠ q in l, (q.2 : ℝ) < 1 / 2 := hv.eventually (gt_mem_nhds hv0)
      filter_upwards [hgood, hlow] with q h1 h2
      exact amp_lower h1.1 h1.2.1 h1.2.2 h2.le
    rw [max_eq_left (by linarith)]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using hlim
  · rw [max_eq_right (by linarith), Complex.ofReal_zero]
    refine squeeze_zero_norm' ?_ (show Tendsto
      (fun q : I × I => scale L q.1 + max (1 - 2 * (q.2 : ℝ)) 0) l (𝓝 0) from ?_)
    · filter_upwards [hgood] with q h
      exact norm_amp_le h.1 h.2.1 h.2.2
    · have := hδ.add (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hv)).max
        (tendsto_const_nhds (x := (0 : ℝ))))
      rwa [zero_add, max_eq_right (by linarith)] at this

private lemma continuous_amp {L : I → ℂ} (hc : ContinuousOn L (Set.Ioi (0 : I)))
    (hn : ∀ t, 0 < t → (L t).re < 0)
    (hr : Tendsto (fun t => (L t).re) (𝓝[>] (0 : I)) atBot)
    (hi : ∃ y : ℝ, Tendsto (fun t => (L t).im) (𝓝[>] (0 : I)) (𝓝 y)) :
    Continuous (amp L) := by
  have hS : IsOpen {q : I × I | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hT : Continuous (fun q : I × I => (((max (1 - 2 * (q.2 : ℝ)) 0 : ℝ) : ℂ))) := by
    fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.1 = 0
  · obtain ⟨t, v0⟩ := q
    simp only at hq
    subst hq
    have hval : amp L (0, v0) = ((max (1 - 2 * (v0 : ℝ)) 0 : ℝ) : ℂ) := by simp [amp]
    rw [ContinuousAt, hval, ← nhdsWithin_univ, ← Set.union_compl_self {q : I × I | 0 < q.1},
      nhdsWithin_union, tendsto_sup]
    constructor
    · have e : {q : I × I | 0 < q.1} = Set.Ioi (0 : I) ×ˢ Set.univ := by ext; simp
      rw [e, nhdsWithin_prod_eq, nhdsWithin_univ]
      exact tendsto_amp hn hr hi v0
    · have h := (hT.tendsto ((0 : I), v0)).mono_left
        (nhdsWithin_le_nhds (s := {q : I × I | 0 < q.1}ᶜ))
      refine Tendsto.congr' ?_ h
      filter_upwards [eventually_mem_nhdsWithin] with q hq
      have : q.1 = 0 := le_antisymm (not_lt.1 hq) bot_le
      simp [amp, this]
  · have hpos : 0 < q.1 := unitInterval.pos_iff_ne_zero.mpr hq
    have hg : ContinuousAt (fun q : I × I => Complex.exp ((par L q.1 q.2 : ℝ) * L q.1)) q := by
      refine (ContinuousOn.continuousAt ?_ (hS.mem_nhds hpos))
      refine Complex.continuous_exp.comp_continuousOn
        (((Complex.continuous_ofReal.comp continuous_subtype_val).comp_continuousOn
          (continuousOn_par hc hn)).mul (hc.comp continuous_fst.continuousOn fun q hq => hq))
    refine hg.congr ?_
    filter_upwards [hS.mem_nhds hpos] with q' hq'
    exact (amp_pos (ne_of_gt hq')).symm

/-- A radial parametrization of the actual neck, continuous up to the two
central discs. Both seams and the waist stay fixed in parameter space, and
at the long endpoint the original parametrization is used. C2.5 and C2.16
of #2721 for trperiod, Lemma `lem:gen`. -/
theorem radial_cylinder (a b : ℂ) (L : I → ℂ)
    (hc : ContinuousOn L (Set.Ioi (0 : I)))
    (hn : ∀ t, 0 < t → (L t).re < 0)
    (hr : Tendsto (fun t => (L t).re) (𝓝[>] (0 : I)) atBot)
    (hi : ∃ y : ℝ, Tendsto (fun t => (L t).im) (𝓝[>] (0 : I)) (𝓝 y)) :
    ∃ (u : I → I → I) (F : C(I × I × Circle, ℂ × ℂ)),
      ContinuousOn (fun q : I × I => u q.1 q.2) {q | 0 < q.1} ∧
      (∀ t, u t 0 = 0 ∧ u t 1 = 1 ∧
        ∀ v : I, (v : ℝ) = 1 / 2 → u t v = v) ∧
      (∀ v, u 1 v = v) ∧
      (∀ t, 0 < t → ∀ v z, F (t, v, z) = neck a b (L t) (u t v, z)) ∧
      ∀ v z, F (0, v, z) = cone a b (v, z) := by
  have hA := continuous_amp hc hn hr hi
  let F : C(I × I × Circle, ℂ × ℂ) :=
    { toFun := fun x => (a * (x.2.2 : ℂ) * amp L (x.1, x.2.1),
        b * (↑(x.2.2⁻¹) : ℂ) * amp L (x.1, σ x.2.1))
      continuous_toFun := by
        have hz : Continuous (fun x : I × I × Circle => (x.2.2 : ℂ)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
        have hz' : Continuous (fun x : I × I × Circle => (↑(x.2.2⁻¹) : ℂ)) :=
          continuous_subtype_val.comp
            (show Continuous (fun x : I × I × Circle => x.2.2⁻¹) from continuous_snd.snd.inv)
        have h1 : Continuous (fun x : I × I × Circle => amp L (x.1, x.2.1)) :=
          hA.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        have h2 : Continuous (fun x : I × I × Circle => amp L (x.1, σ x.2.1)) :=
          hA.comp (continuous_fst.prodMk
            (unitInterval.continuous_symm.comp (continuous_fst.comp continuous_snd)))
        exact ((continuous_const.mul hz).mul h1).prodMk ((continuous_const.mul hz').mul h2) }
  refine ⟨par L, F, continuousOn_par hc hn, fun t => ?_, fun v => ?_, fun t ht v z => ?_,
    fun v z => ?_⟩
  · by_cases ht : t = 0
    · simp [par, ht]
    · have h := hn t (unitInterval.pos_iff_ne_zero.mpr ht)
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, fun v hv => Subtype.ext ?_⟩
      · rw [par_val ht h, Set.Icc.coe_zero, rad]
        norm_num [low_zero, low_half h.ne]
      · rw [par_val ht h, Set.Icc.coe_one, rad]
        norm_num [low_zero, low_half h.ne]
      · rw [par_val ht h, hv, rad]
        norm_num
  · have h1 : (1 : I) ≠ 0 := one_ne_zero
    apply Subtype.ext
    rw [par_val h1 (hn 1 (unitInterval.pos_iff_ne_zero.mpr h1)), rad]
    simp only [low, cut_one, sub_self, zero_mul, zero_add, one_mul]
    rcases le_total (v : ℝ) (1 / 2) with hv | hv
    · rw [min_eq_left hv, min_eq_right (by linarith)]
      ring
    · rw [min_eq_right hv, min_eq_left (by linarith)]
      ring
  · have ht' : t ≠ 0 := ne_of_gt ht
    have e := par_symm hn t v
    simp only [F, ContinuousMap.coe_mk, neck, traverse, amp_pos (L := L) (q := (t, v)) ht',
      amp_pos (L := L) (q := (t, σ v)) ht', e]
    push_cast
    rfl
  · refine Prod.ext ?_ ?_ <;> simp [F, cone, amp, unitInterval.coe_symm_eq]
    ring_nf
    simp

end SectionConjecture.LogBound.PlaneAnchor.Node
