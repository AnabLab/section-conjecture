import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# A holomorphic primitive on a nodal collar

Let `f (y, u, v)` be holomorphic near the origin of `(ι → ℂ) × ℂ × ℂ`. On the fibres `u * v = w`
the relative form `f du/u` is the sum of one logarithmic term `A (y, w) du/u` and an exact form
`dQ`, with `A` and `Q` holomorphic near the origin. In terms of the vector field
`D = u ∂_u - v ∂_v` this says `f = A (y, u * v) + D Q`, which is `PlaneAnchor.collar`. It is
C2 step 4 (i) of the plan on issue #2721.

The proof averages `f` over the circle action `(y, u, v) ↦ (y, exp (i t) u, exp (-i t) v)`, whose
generator is `i D`. With `F t = f (y, exp (i t) u, exp (-i t) v)` and `T = 2 π` put
`M = T⁻¹ ∫ F` and `Q = i T⁻¹ ∫ t F`, integrals over `[0, T]`.

* The function `z ↦ (t ↦ F t)` is holomorphic with values in the Banach space `C([0, T], ℂ)`
  (`analyticAt_orbitMap`), because its values at each `t` are holomorphic. So `M` and `Q`, which
  arise from it by continuous linear functionals, are holomorphic, and we may differentiate under
  the integral sign.
* `F' = i D F`, so `D M = 0` by periodicity and `D Q = f - M` by integration by parts.
* `D M = 0` implies that `M` depends only on `(y, u * v)`: move `(u, v)` to `(c, u * v / c)` along
  `(exp (s l) u, exp (-s l) v)`, where `l` is a logarithm of `c / u` (`eq_section_of_ne_zero`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Set Filter Metric Topology MeasureTheory

namespace Collar

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The action `(y, u, v) ↦ (y, exp s * u, exp (-s) * v)` of `s : ℂ`. -/
def rot (s : ℂ) : (Y × ℂ × ℂ) →L[ℂ] (Y × ℂ × ℂ) :=
  (ContinuousLinearMap.id ℂ Y).prodMap
    ((Complex.exp s • ContinuousLinearMap.id ℂ ℂ).prodMap
      (Complex.exp (-s) • ContinuousLinearMap.id ℂ ℂ))

/-- The generator `(y, u, v) ↦ (0, u, -v)` of the action `rot`. -/
def gen (z : Y × ℂ × ℂ) : Y × ℂ × ℂ := (0, z.2.1, -z.2.2)

/-- The action `rot` in coordinates. -/
theorem rot_apply (s : ℂ) (z : Y × ℂ × ℂ) :
    rot s z = (z.1, Complex.exp s * z.2.1, Complex.exp (-s) * z.2.2) := rfl

/-- The generator commutes with the action. -/
theorem gen_rot (s : ℂ) (z : Y × ℂ × ℂ) : gen (rot s z) = rot s (gen z) := by
  simp [gen, rot_apply]

/-- The derivative of `s ↦ rot s z` is the generator at the moved point. -/
theorem hasDerivAt_rot (s : ℂ) (z : Y × ℂ × ℂ) :
    HasDerivAt (fun s ↦ rot s z) (gen (rot s z)) s := by
  have h1 := (Complex.hasDerivAt_exp s).mul_const z.2.1
  have h2 := ((hasDerivAt_neg s).cexp).mul_const z.2.2
  have h3 : HasDerivAt (fun s ↦ Complex.exp (-s) * z.2.2) (-(Complex.exp (-s) * z.2.2)) s := by
    simpa using h2
  exact (hasDerivAt_const s z.1).prodMk (h1.prodMk h3)

/-- The circle action is jointly continuous. -/
theorem continuous_circle {α : Type*} [TopologicalSpace α] {τ : α → ℝ} {ζ : α → Y × ℂ × ℂ}
    (hτ : Continuous τ) (hζ : Continuous ζ) :
    Continuous fun a ↦ rot (τ a * Complex.I) (ζ a) := by
  simp only [rot_apply]
  fun_prop

/-- The derivative of a function along a real line in an orbit. -/
theorem hasDerivAt_comp_rot {H : Y × ℂ × ℂ → ℂ} (l : ℂ) (t : ℝ) (z : Y × ℂ × ℂ)
    (hH : DifferentiableAt ℂ H (rot (t * l) z)) :
    HasDerivAt (fun t : ℝ ↦ H (rot (t * l) z))
      (fderiv ℂ H (rot (t * l) z) (gen (rot (t * l) z)) * l) t := by
  have h1 := hH.hasFDerivAt.comp_hasDerivAt (t * l : ℂ) (hasDerivAt_rot _ z)
  have h2 : HasDerivAt (fun x : ℂ ↦ x * l) l (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const l
  exact (h1.comp (t : ℂ) h2).comp_ofReal

/-- `exp (-(t * I))` has norm one for real `t`. -/
theorem norm_exp_ofReal_mul_I_neg (t : ℝ) : ‖Complex.exp (-(t * Complex.I))‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I (-t)

/-- The circle action preserves the norm. -/
theorem norm_rot (t : ℝ) (z : Y × ℂ × ℂ) : ‖rot (t * Complex.I) z‖ = ‖z‖ := by
  simp [rot_apply, Prod.norm_def, Complex.norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I_neg]

/-! ### The orbit map -/

/-- The time interval `[0, 2 π]`. -/
abbrev Period : Set ℝ := Icc (0 : ℝ) (2 * Real.pi)

open Classical in
/-- The restriction of `f` to the circle orbit of `z`, as a continuous function on `[0, 2 π]`;
zero if this restriction is not continuous. -/
def orbitMap (f : Y × ℂ × ℂ → ℂ) (z : Y × ℂ × ℂ) : C(Period, ℂ) :=
  if h : Continuous fun t : Period ↦ f (rot ((t : ℝ) * Complex.I) z) then ⟨_, h⟩ else 0

variable {f : Y × ℂ × ℂ → ℂ} {r : ℝ}

/-- The circle action preserves balls around the origin. -/
theorem rot_mem {z : Y × ℂ × ℂ} (hz : z ∈ ball 0 r) (t : ℝ) :
    rot (t * Complex.I) z ∈ ball 0 r := by
  rw [mem_ball_zero_iff] at hz ⊢
  rwa [norm_rot]

/-- The value of `orbitMap f z` at time `t`, for `z` in the ball. -/
theorem orbitMap_apply (hf : ContinuousOn f (ball 0 r)) {z : Y × ℂ × ℂ} (hz : z ∈ ball 0 r)
    (t : Period) : orbitMap f z t = f (rot ((t : ℝ) * Complex.I) z) := by
  have hg : Continuous fun t : Period ↦ rot ((t : ℝ) * Complex.I) z :=
    continuous_circle continuous_subtype_val continuous_const
  have h : Continuous fun t : Period ↦ f (rot ((t : ℝ) * Complex.I) z) :=
    hf.comp_continuous hg fun t ↦ rot_mem hz t
  simp [orbitMap, h]

/-- The orbit map is continuous on the ball, with values in `C(Period, ℂ)`. -/
theorem continuousOn_orbitMap (hf : ContinuousOn f (ball 0 r)) :
    ContinuousOn (orbitMap f) (ball 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hg : Continuous fun p : ball (0 : Y × ℂ × ℂ) r × Period ↦
      rot (((p.2 : ℝ) : ℂ) * Complex.I) (p.1 : Y × ℂ × ℂ) :=
    continuous_circle (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  have h : Continuous fun p : ball (0 : Y × ℂ × ℂ) r × Period ↦
      f (rot (((p.2 : ℝ) : ℂ) * Complex.I) p.1) :=
    hf.comp_continuous hg fun p ↦ rot_mem p.1.2 _
  exact h.congr fun p ↦ (orbitMap_apply hf p.1.2 p.2).symm

variable [FiniteDimensional ℂ Y]

/-- The orbit map is holomorphic with values in the space of continuous functions. -/
theorem analyticAt_orbitMap (hf : AnalyticOnNhd ℂ f (ball 0 r)) {z : Y × ℂ × ℂ}
    (hz : z ∈ ball 0 r) : AnalyticAt ℂ (orbitMap f) z := by
  rw [OAI.NumberTheory.Transcendence.Analytic.analyticAt_continuousMap_iff]
  filter_upwards [isOpen_ball.mem_nhds hz] with x hx
  refine ⟨(continuousOn_orbitMap hf.continuousOn).continuousAt (isOpen_ball.mem_nhds hx),
    fun t ↦ ?_⟩
  refine ((hf _ (rot_mem hx t)).comp ((rot ((t : ℝ) * Complex.I)).analyticAt x)).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with x' hx'
  exact (orbitMap_apply hf.continuousOn hx' t).symm

/-- The derivative of the orbit map along the generator is the derivative of `f` along it. -/
theorem fderiv_orbitMap_gen (hf : AnalyticOnNhd ℂ f (ball 0 r)) {z : Y × ℂ × ℂ}
    (hz : z ∈ ball 0 r) (t : Period) :
    fderiv ℂ (orbitMap f) z (gen z) t =
      fderiv ℂ f (rot ((t : ℝ) * Complex.I) z) (gen (rot ((t : ℝ) * Complex.I) z)) := by
  have h1 := ((ContinuousMap.evalCLM ℂ t).hasFDerivAt (x := orbitMap f z)).comp z
    (analyticAt_orbitMap hf hz).differentiableAt.hasFDerivAt
  have h2 := (hf _ (rot_mem hz t)).differentiableAt.hasFDerivAt.comp z
    (rot ((t : ℝ) * Complex.I) : (Y × ℂ × ℂ) →L[ℂ] _).hasFDerivAt
  have h3 : (ContinuousMap.evalCLM ℂ t : C(Period, ℂ) → ℂ) ∘ orbitMap f =ᶠ[𝓝 z]
      f ∘ rot ((t : ℝ) * Complex.I) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact orbitMap_apply hf.continuousOn hx t
  have h4 := congrArg (fun L ↦ L (gen z)) (h1.unique (h2.congr_of_eventuallyEq h3))
  rw [gen_rot]
  exact h4

/-! ### Weighted averages -/

/-- Integration over `[0, 2 π]` against a continuous weight, as a continuous linear functional. -/
def weighted (w : C(ℝ, ℂ)) : C(Period, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..2 * Real.pi,
        w t * IccExtend Real.two_pi_pos.le g t
      map_add' := fun g h ↦ by
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp [IccExtend, mul_add]
        · exact (w.continuous.mul g.continuous.Icc_extend').intervalIntegrable _ _
        · exact (w.continuous.mul h.continuous.Icc_extend').intervalIntegrable _ _
      map_smul' := fun a g ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [IccExtend, Function.comp_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring } <| by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Period) w.continuous.continuousOn
    refine ⟨C * |2 * Real.pi - 0|, fun g ↦ ?_⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * ‖g‖)
      fun t ht ↦ ?_).trans_eq (by ring)
    rw [uIoc_of_le Real.two_pi_pos.le] at ht
    have h := hC t (Ioc_subset_Icc_self ht)
    rw [norm_mul]
    exact mul_le_mul h (g.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans h)

/-- The functional `weighted w` as an interval integral over `[0, 2π]`. -/
theorem weighted_eq (w : C(ℝ, ℂ)) (g : C(Period, ℂ)) (F : ℝ → ℂ)
    (h : ∀ t : Period, g t = F t) :
    weighted w g = ∫ t in (0 : ℝ)..2 * Real.pi, w t * F t := by
  change ∫ t in (0 : ℝ)..2 * Real.pi, w t * IccExtend Real.two_pi_pos.le g t = _
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le Real.two_pi_pos.le] at ht
  simp only [IccExtend_of_mem _ _ ht, h ⟨t, ht⟩]

/-- Weighted circle averages of a holomorphic function are holomorphic. -/
theorem analyticAt_weighted (hf : AnalyticOnNhd ℂ f (ball 0 r)) (w : C(ℝ, ℂ))
    {z : Y × ℂ × ℂ} (hz : z ∈ ball 0 r) :
    AnalyticAt ℂ (fun z ↦ weighted w (orbitMap f z)) z :=
  ((weighted w).analyticAt _).comp (analyticAt_orbitMap hf hz)

/-- Integration by parts: if the weight `w` has derivative `w'`, then the derivative of the
weighted average along the generator is a boundary term minus the average with weight `w'`. -/
theorem fderiv_weighted_gen (hf : AnalyticOnNhd ℂ f (ball 0 r)) (w w' : C(ℝ, ℂ))
    (hw : ∀ t, HasDerivAt w (w' t) t) {z : Y × ℂ × ℂ} (hz : z ∈ ball 0 r) :
    fderiv ℂ (fun z ↦ weighted w (orbitMap f z)) z (gen z) * Complex.I =
      (w (2 * Real.pi) - w 0) * f z - weighted w' (orbitMap f z) := by
  have hd := (analyticAt_orbitMap hf hz).differentiableAt
  have h1 : fderiv ℂ (fun z ↦ weighted w (orbitMap f z)) z (gen z) =
      weighted w (fderiv ℂ (orbitMap f) z (gen z)) := by
    have := (weighted w).hasFDerivAt.comp z hd.hasFDerivAt
    exact congrArg (fun L ↦ L (gen z)) this.fderiv
  let F : ℝ → ℂ := fun t ↦ f (rot (t * Complex.I) z)
  let F' : ℝ → ℂ := fun t ↦
    fderiv ℂ f (rot (t * Complex.I) z) (gen (rot (t * Complex.I) z)) * Complex.I
  have hF (t : ℝ) : HasDerivAt F (F' t) t :=
    hasDerivAt_comp_rot Complex.I t z (hf _ (rot_mem hz t)).differentiableAt
  have hrot : Continuous fun t : ℝ ↦ rot (t * Complex.I) z :=
    continuous_circle continuous_id continuous_const
  have hF' : Continuous F' := by
    refine Continuous.mul (Continuous.clm_apply ?_ ?_) continuous_const
    · exact hf.fderiv.continuousOn.comp_continuous hrot fun t ↦ rot_mem hz t
    · simp only [gen]
      fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (fun t _ ↦ hw t) (fun t _ ↦ hF t) (w'.continuous.intervalIntegrable _ _)
    (hF'.intervalIntegrable _ _)
  have h0 : F 0 = f z := by simp [F, rot_apply]
  have h2 : F (2 * Real.pi) = f z := by
    simp [F, rot_apply, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  rw [h0, h2] at hparts
  have h3 := weighted_eq w _
    (fun t ↦ fderiv ℂ f (rot (t * Complex.I) z) (gen (rot (t * Complex.I) z)))
    (fderiv_orbitMap_gen hf hz)
  have h4 := weighted_eq w' _ F (orbitMap_apply hf.continuousOn hz)
  rw [h1, h3, h4, ← intervalIntegral.integral_mul_const, sub_mul, ← hparts]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_assoc _ _ _

/-! ### Functions killed by the generator -/

omit [FiniteDimensional ℂ Y] in
/-- A holomorphic function on a polydisc which is killed by the generator depends only on
`(y, u * v)`, at points with `u ≠ 0`. -/
theorem eq_section_of_ne_zero {M : Y × ℂ × ℂ → ℂ} (hM : DifferentiableOn ℂ M (ball 0 r))
    (hD : ∀ z ∈ ball (0 : Y × ℂ × ℂ) r, fderiv ℂ M z (gen z) = 0) {c : ℝ} (hc : 0 < c)
    (hcr : c < r) {y : Y} {u v : ℂ} (hy : ‖y‖ < r) (hu : ‖u‖ ≤ c) (hu0 : u ≠ 0) (hv : ‖v‖ < r) :
    M (y, u, v) = M (y, c, u * v / c) := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set l : ℂ := Complex.log (c / u) with hl
  have hexp : Complex.exp l = c / u := Complex.exp_log (div_ne_zero hc0 hu0)
  have hre : 0 ≤ l.re := by
    rw [hl, Complex.log_re]
    refine Real.log_nonneg ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact (one_le_div (norm_pos_iff.2 hu0)).2 hu
  have hnorm : ‖u‖ * Real.exp l.re = c := by
    rw [← Complex.norm_exp, hexp, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
    field_simp [norm_ne_zero_iff.2 hu0]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, rot (t * l) (y, u, v) ∈ ball (0 : Y × ℂ × ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff, rot_apply, Prod.norm_def, Prod.norm_def]
    refine max_lt hy (max_lt ?_ ?_)
    · refine lt_of_le_of_lt ?_ hcr
      rw [← hnorm, norm_mul, mul_comm, Complex.norm_exp, Complex.re_ofReal_mul]
      gcongr
      exact mul_le_of_le_one_left hre ht.2
    · refine lt_of_le_of_lt ?_ hv
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (mul_nonneg ht.1 hre)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ M (rot (t * l) (y, u, v))) 0 t := by
    intro t ht
    have h := hasDerivAt_comp_rot l t (y, u, v)
      (hM.differentiableAt (isOpen_ball.mem_nhds (hmem t ht)))
    rwa [hD _ (hmem t ht), zero_mul] at h
  have h := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have h1 : rot (((1 : ℝ) : ℂ) * l) (y, u, v) = (y, (c : ℂ), u * v / c) := by
    rw [Complex.ofReal_one, one_mul, rot_apply, Complex.exp_neg, hexp]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact div_mul_cancel₀ _ hu0
    · simp only [inv_div]
      ring
  have h0 : rot (((0 : ℝ) : ℂ) * l) (y, u, v) = (y, u, v) := by simp [rot_apply]
  rw [h1, h0] at h
  exact h.symm

omit [FiniteDimensional ℂ Y] in
/-- The same conclusion near the origin without the condition `u ≠ 0`, by continuity. -/
theorem eq_section {M : Y × ℂ × ℂ → ℂ} (hM : DifferentiableOn ℂ M (ball 0 r))
    (hD : ∀ z ∈ ball (0 : Y × ℂ × ℂ) r, fderiv ℂ M z (gen z) = 0) {c : ℝ} (hc : 0 < c)
    (hcr : c < r) {y : Y} {u v : ℂ} (hy : ‖y‖ < r) (hu : ‖u‖ ≤ c) (hv : ‖v‖ < r) :
    M (y, u, v) = M (y, c, u * v / c) := by
  rcases ne_or_eq u 0 with hu0 | rfl
  · exact eq_section_of_ne_zero hM hD hc hcr hy hu hu0 hv
  have hr : 0 < r := hc.trans hcr
  have hcont {z : Y × ℂ × ℂ} (hz : z ∈ ball 0 r) : ContinuousAt M z :=
    (hM.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  have h1 : ContinuousAt (fun u : ℂ ↦ M (y, u, v)) 0 := by
    refine ContinuousAt.comp (f := fun u : ℂ ↦ (y, u, v)) (hcont ?_) (by fun_prop)
    simp [Prod.norm_def, hy, hv]
  have h2 : ContinuousAt (fun u : ℂ ↦ M (y, c, u * v / c)) 0 := by
    refine ContinuousAt.comp (f := fun u : ℂ ↦ (y, (c : ℂ), u * v / c)) (hcont ?_) (by fun_prop)
    simp [Prod.norm_def, hy, hr, abs_of_pos hc, hcr]
  refine tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.tendsto.mono_left nhdsWithin_le_nhds) (l := 𝓝[≠] (0 : ℂ)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) hc)]
    with x hx0 hx
  exact eq_section_of_ne_zero hM hD hc hcr hy (mem_closedBall_zero_iff.1 hx) hx0 hv

end Collar

open Collar in
/-- Separate the logarithmic coefficient of a relative differential on u*v = w.
The parameters in the first factor may vary.

The proof averages over the circle action `(u, v) ↦ (exp (i t) u, exp (-i t) v)`; see the
module docstring. -/
theorem collar {ι : Type} [Fintype ι]
    (f : (ι → ℂ) × ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ (A : (ι → ℂ) × ℂ → ℂ) (Q : (ι → ℂ) × ℂ × ℂ → ℂ),
      AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ Q 0 ∧
      ∀ᶠ z in nhds (0 : (ι → ℂ) × ℂ × ℂ),
        f z = A (z.1, z.2.1 * z.2.2) +
          fderiv ℂ Q z (0, z.2.1, -z.2.2) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  have hf' : AnalyticOnNhd ℂ f (ball 0 r) := hball
  let one : C(ℝ, ℂ) := ⟨fun _ ↦ 1, continuous_const⟩
  let lin : C(ℝ, ℂ) := ⟨fun t ↦ t, Complex.continuous_ofReal⟩
  let T : ℂ := 2 * Real.pi
  have hT : T ≠ 0 := by simp [T, Real.pi_ne_zero]
  -- The unnormalized averages: `M₀ = T M` and `Q = i T⁻¹ Q₀`.
  let M₀ : (ι → ℂ) × ℂ × ℂ → ℂ := fun z ↦ weighted one (orbitMap f z)
  let Q₀ : (ι → ℂ) × ℂ × ℂ → ℂ := fun z ↦ weighted lin (orbitMap f z)
  have hM {z : (ι → ℂ) × ℂ × ℂ} (hz : z ∈ ball 0 r) : AnalyticAt ℂ M₀ z :=
    analyticAt_weighted hf' one hz
  have hQ {z : (ι → ℂ) × ℂ × ℂ} (hz : z ∈ ball 0 r) : AnalyticAt ℂ Q₀ z :=
    analyticAt_weighted hf' lin hz
  have hDM : ∀ z ∈ ball (0 : (ι → ℂ) × ℂ × ℂ) r, fderiv ℂ M₀ z (gen z) = 0 := by
    intro z hz
    have h := fderiv_weighted_gen hf' one 0 (fun t ↦ hasDerivAt_const t (1 : ℂ)) hz
    have h0 : weighted 0 (orbitMap f z) = 0 := by
      rw [weighted_eq 0 _ (fun t ↦ f (rot (t * Complex.I) z)) (orbitMap_apply hf'.continuousOn hz)]
      simp
    rw [h0] at h
    simpa [one] using h
  have hDQ : ∀ z ∈ ball (0 : (ι → ℂ) × ℂ × ℂ) r,
      fderiv ℂ Q₀ z (gen z) * Complex.I = T * f z - M₀ z := by
    intro z hz
    have h := fderiv_weighted_gen hf' lin one (fun t ↦ (hasDerivAt_id (t : ℂ)).comp_ofReal) hz
    simpa [lin, T] using h
  have hc : 0 < r / 2 := half_pos hr
  have hcr : r / 2 < r := half_lt_self hr
  refine ⟨fun p ↦ T⁻¹ * M₀ (p.1, ((r / 2 : ℝ) : ℂ), p.2 / ((r / 2 : ℝ) : ℂ)),
    fun z ↦ (T⁻¹ * Complex.I) * Q₀ z, ?_, analyticAt_const.mul (hQ (mem_ball_self hr)), ?_⟩
  · refine analyticAt_const.mul (AnalyticAt.comp
      (f := fun p : (ι → ℂ) × ℂ ↦ (p.1, ((r / 2 : ℝ) : ℂ), p.2 / ((r / 2 : ℝ) : ℂ))) (hM ?_) ?_)
    · rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
      simp [hr, hcr]
    · exact analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.div_const))
  · filter_upwards [ball_mem_nhds _ hc] with z hz
    have hz' : z ∈ ball (0 : (ι → ℂ) × ℂ × ℂ) r := ball_subset_ball hcr.le hz
    have hn := mem_ball_zero_iff.1 hz
    have h1 : ‖z.1‖ < r / 2 := (norm_fst_le z).trans_lt hn
    have h2 : ‖z.2‖ < r / 2 := (norm_snd_le z).trans_lt hn
    have hA := eq_section (fun x hx ↦ (hM hx).differentiableAt.differentiableWithinAt) hDM hc hcr
      (h1.trans hcr) ((norm_fst_le z.2).trans h2.le)
      (((norm_snd_le z.2).trans_lt h2).trans hcr)
    have hfd : fderiv ℂ (fun z ↦ (T⁻¹ * Complex.I) * Q₀ z) z (0, z.2.1, -z.2.2) =
        (T⁻¹ * Complex.I) * fderiv ℂ Q₀ z (gen z) := by
      rw [fderiv_const_mul (hQ hz').differentiableAt]
      rfl
    have hz3 : M₀ (z.1, z.2.1, z.2.2) = M₀ z := rfl
    rw [hfd]
    rw [← hA, hz3, mul_assoc, mul_comm Complex.I, hDQ z hz', mul_sub, inv_mul_cancel_left₀ hT]
    ring

end SectionConjecture.LogBound.PlaneAnchor
