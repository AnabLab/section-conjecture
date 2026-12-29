import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Integrating relative forms on coordinate discs

For a holomorphic coefficient `f (p,z)`, integration along the radius from
`c` to `z` gives a primitive holomorphic jointly in the parameter and the
fibre coordinate. The integral along a moving arc in the disc therefore
depends holomorphically on the parameter whenever the endpoints do.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set Filter Metric Topology MeasureTheory

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {U : Set Y} {c z : ℂ} {r : ℝ} {f : Y × ℂ → ℂ} {p : Y}

/-- Integration on the straight segment from the centre to the given point. -/
def primitive (c : ℂ) (f : Y × ℂ → ℂ) (x : Y × ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f (x.1, c + t * (x.2 - c)) * (x.2 - c)

/-- The endpoint term on a disc depends only on the restricted coefficient
and the two endpoints, even for different parameter spaces. -/
theorem primitive_face {Y Y' : Type*} {p : Y} {p' : Y'} {c a b a' b' : ℂ} {r : ℝ}
    {f : Y × ℂ → ℂ} {g : Y' × ℂ → ℂ}
    (ha : a ∈ ball c r) (hb : b ∈ ball c r) (ea : a = a') (eb : b = b')
    (h : ∀ u ∈ ball c r, f (p, u) = g (p', u)) :
    primitive c f (p, b) - primitive c f (p, a) =
      primitive c g (p', b') - primitive c g (p', a') := by
  have e (z : ℂ) (hz : z ∈ ball c r) : primitive c f (p, z) = primitive c g (p', z) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    refine congrArg (· * (z - c)) (h (c + t * (z - c)) ?_)
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
  rw [e _ hb, e _ ha, ea, eb]

private lemma segment_mem (hz : z ∈ ball c r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c + t * (z - c) ∈ ball c r := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz

private lemma integrate_derivative {g Q : ℂ → ℂ} {a b : ℝ} {γ v : ℝ → ℂ}
    (hg : ContinuousOn g (ball c r))
    (hQ : ∀ w ∈ ball c r, HasDerivAt Q (g w) w)
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (v t) t)
    (hv : ContinuousOn v (uIcc a b)) (hm : MapsTo γ (uIcc a b) (ball c r)) :
    (∫ t in a..b, g (γ t) * v t) = Q (γ b) - Q (γ a) := by
  have h : ContinuousOn (fun t => g (γ t) * v t) (uIcc a b) :=
    (hg.comp (HasDerivAt.continuousOn hγ) hm).mul hv
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hQ _ (hm ht)).comp t (hγ t ht)) h.intervalIntegrable

private lemma slice_analytic (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hp : p ∈ U) :
    AnalyticOnNhd ℂ (fun z => f (p,z)) (ball c r) :=
  fun _ hz => (hf _ ⟨hp, hz⟩).comp (analyticAt_const.prod analyticAt_id)

/-- The complex derivative in the fibre coordinate recovers the coefficient. -/
theorem hasDerivAt_primitive (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hp : p ∈ U)
    (hz : z ∈ ball c r) :
    HasDerivAt (fun w => primitive c f (p,w)) (f (p,z)) z := by
  have hs := slice_analytic hf hp
  obtain ⟨Q, hQc, hQ⟩ := hs.differentiableOn.isExactOn_ball.with_val_at c 0
  refine (hQ z hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have d (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => c + s * (w - c)) (w - c) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.mul_const (w - c)).const_add c)
  have e := integrate_derivative hs.continuousOn hQ d continuousOn_const
    (fun t ht => segment_mem hw (by simpa using ht))
  simpa [primitive, hQc] using e

/-- The fundamental theorem on a real arc, with either orientation. -/
theorem integral_eq {a b : ℝ} {γ v : ℝ → ℂ}
    (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hp : p ∈ U)
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (v t) t)
    (hv : ContinuousOn v (uIcc a b)) (hm : MapsTo γ (uIcc a b) (ball c r)) :
    (∫ t in a..b, f (p, γ t) * v t) = primitive c f (p, γ b) - primitive c f (p, γ a) :=
  integrate_derivative (slice_analytic hf hp).continuousOn
    (fun _ hz => hasDerivAt_primitive hf hp hz) hγ hv hm

/-- The same endpoint formula for a path that is only C¹ on the closed
interval. The endpoint derivatives are taken within that interval. -/
theorem integral_eq_of_contDiffOn {a b : ℝ} {γ : ℝ → ℂ}
    (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hp : p ∈ U)
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b)) (hm : MapsTo γ (uIcc a b) (ball c r)) :
    (∫ t in a..b, f (p, γ t) * derivWithin γ (uIcc a b) t) =
      primitive c f (p, γ b) - primitive c f (p, γ a) := by
  obtain rfl | hne := eq_or_ne a b
  · simp
  have hQ : ContinuousOn (fun z => primitive c f (p,z)) (ball c r) :=
    HasDerivAt.continuousOn (fun _ hz => hasDerivAt_primitive hf hp hz)
  have hv := hγ.continuousOn_derivWithin (uniqueDiffOn_uIcc hne) le_rfl
  have hg := (slice_analytic hf hp).continuousOn.comp hγ.continuousOn hm
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hQ.comp hγ.continuousOn hm) ?_
    (hg.mul hv).intervalIntegrable
  intro t ht
  have ht' : t ∈ uIcc a b := mem_Icc_of_Ioo ht
  have d := (hγ.differentiableOn one_ne_zero t ht').hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  exact ((hasDerivAt_primitive hf hp (hm ht')).comp t d).hasDerivWithinAt

private abbrev T : Set ℝ := Icc (0 : ℝ) 1

/-- Integration as a continuous functional on the compact time interval. -/
private def integrate : C(T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun g => ∫ t in (0 : ℝ)..1, IccExtend zero_le_one g t
      map_add' := fun g h => by
        rw [← intervalIntegral.integral_add]
        · exact intervalIntegral.integral_congr fun _ _ => rfl
        · exact g.continuous.Icc_extend'.intervalIntegrable _ _
        · exact h.continuous.Icc_extend'.intervalIntegrable _ _
      map_smul' := fun a g => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => rfl } <| by
    refine ⟨1, fun g => ?_⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖)
      (fun _ _ => g.norm_coe_le_norm _)).trans_eq ?_
    simp

open Classical in
private def radii (c : ℂ) (f : Y × ℂ → ℂ) (x : Y × ℂ) : C(T, ℂ) :=
  if h : Continuous fun t : T => f (x.1, c + (t : ℝ) * (x.2 - c)) then ⟨_, h⟩ else 0

omit [NormedSpace ℂ Y] in
private lemma radii_apply (hf : ContinuousOn f (U ×ˢ ball c r))
    {x : Y × ℂ} (hx : x ∈ U ×ˢ ball c r) (t : T) :
    radii c f x t = f (x.1, c + (t : ℝ) * (x.2 - c)) := by
  have h : Continuous fun t : T => f (x.1, c + (t : ℝ) * (x.2 - c)) :=
    hf.comp_continuous (by fun_prop) fun t => ⟨hx.1, segment_mem hx.2 t.2⟩
  simp [radii, h]

omit [NormedSpace ℂ Y] in
private lemma continuousOn_radii (hf : ContinuousOn f (U ×ˢ ball c r)) :
    ContinuousOn (radii c f) (U ×ˢ ball c r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun y : (U ×ˢ ball c r) × T =>
      f (y.1.val.1, c + (y.2 : ℝ) * (y.1.val.2 - c)) :=
    hf.comp_continuous (by fun_prop) fun y => ⟨y.1.prop.1, segment_mem y.1.prop.2 y.2.2⟩
  exact h.congr fun y => (radii_apply hf y.1.prop y.2).symm

variable [FiniteDimensional ℂ Y]

private lemma analytic_radii (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) :
    AnalyticOnNhd ℂ (radii c f) (U ×ˢ ball c r) := by
  intro x hx
  rw [OAI.NumberTheory.Transcendence.Analytic.analyticAt_continuousMap_iff]
  have op := ho.prod (isOpen_ball (x := c) (ε := r))
  filter_upwards [op.mem_nhds hx] with y hy
  refine ⟨(continuousOn_radii hf.continuousOn).continuousAt (op.mem_nhds hy), fun t => ?_⟩
  have h : AnalyticAt ℂ (fun w : Y × ℂ => (w.1, c + (t : ℝ) * (w.2 - c))) y :=
    analyticAt_fst.prod (analyticAt_const.add (analyticAt_const.mul
      (analyticAt_snd.sub analyticAt_const)))
  have ha := hf (y.1, c + (t : ℝ) * (y.2 - c)) ⟨hy.1, segment_mem hy.2 t.2⟩
  refine (ha.comp_of_eq h rfl).congr ?_
  filter_upwards [op.mem_nhds hy] with w hw
  exact (radii_apply hf.continuousOn hw t).symm

/-- Holomorphy of the primitive jointly in the base and fibre coordinates. -/
theorem analytic_primitive (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) :
    AnalyticOnNhd ℂ (primitive c f) (U ×ˢ ball c r) := by
  intro x hx
  have h : AnalyticAt ℂ (fun y : Y × ℂ => integrate (radii c f y) * (y.2 - c)) x :=
    ((integrate.analyticAt _).comp (analytic_radii ho hf _ hx)).mul
      (analyticAt_snd.sub analyticAt_const)
  refine h.congr ?_
  filter_upwards [(ho.prod isOpen_ball).mem_nhds hx] with y hy
  symm
  change (∫ t in (0 : ℝ)..1, f (y.1, c + t * (y.2 - c)) * (y.2 - c)) =
    (∫ t in (0 : ℝ)..1, IccExtend zero_le_one (radii c f y) t) * (y.2 - c)
  rw [intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [IccExtend_of_mem _ _ ht]
  exact (radii_apply hf.continuousOn hy ⟨t, ht⟩).symm

/-- A holomorphic germ has a holomorphic relative primitive on a product
of discs about the base point and the fibre point. -/
theorem local_primitive (hf : AnalyticAt ℂ f (p,c)) :
    ∃ r > 0, AnalyticOnNhd ℂ (primitive c f) (ball (p,c) r) ∧
      ∀ y ∈ ball p r, ∀ w ∈ ball c r,
        HasDerivAt (fun z => primitive c f (y,z)) (f (y,w)) w := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  have h : AnalyticOnNhd ℂ f (ball p r ×ˢ ball c r) := by
    rw [ball_prod_same]
    exact hb
  refine ⟨r, hr, ?_, fun _ hy _ hw => hasDerivAt_primitive h hy hw⟩
  rw [← ball_prod_same]
  exact analytic_primitive isOpen_ball h

/-- Only the endpoints of the arc must vary holomorphically in the base. -/
theorem analyticAt_integral {a b : ℝ} {γ v : Y → ℝ → ℂ}
    (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hp : p ∈ U)
    (ha : AnalyticAt ℂ (fun y => γ y a) p) (hb : AnalyticAt ℂ (fun y => γ y b) p)
    (h : ∀ᶠ y in 𝓝 p, (∀ t ∈ uIcc a b, HasDerivAt (γ y) (v y t) t) ∧
      ContinuousOn (v y) (uIcc a b) ∧ MapsTo (γ y) (uIcc a b) (ball c r)) :
    AnalyticAt ℂ (fun y => ∫ t in a..b, f (y, γ y t) * v y t) p := by
  have hQ := analytic_primitive ho hf
  have hm := h.self_of_nhds.2.2
  have h₁ := (hQ _ ⟨hp, hm right_mem_uIcc⟩).comp (analyticAt_id.prod hb)
  have h₀ := (hQ _ ⟨hp, hm left_mem_uIcc⟩).comp (analyticAt_id.prod ha)
  refine (h₁.sub h₀).congr ?_
  filter_upwards [ho.mem_nhds hp, h] with y hy hd
  exact (integral_eq hf hy hd.1 hd.2.1 hd.2.2).symm

/-- Analytic dependence for paths that are C¹ on the closed interval. -/
theorem analyticAt_integral_of_contDiffOn {a b : ℝ} {γ : Y → ℝ → ℂ}
    (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f (U ×ˢ ball c r)) (hp : p ∈ U)
    (ha : AnalyticAt ℂ (fun y => γ y a) p) (hb : AnalyticAt ℂ (fun y => γ y b) p)
    (h : ∀ᶠ y in 𝓝 p, ContDiffOn ℝ 1 (γ y) (uIcc a b) ∧
      MapsTo (γ y) (uIcc a b) (ball c r)) :
    AnalyticAt ℂ (fun y => ∫ t in a..b, f (y, γ y t) * derivWithin (γ y) (uIcc a b) t) p := by
  have hQ := analytic_primitive ho hf
  have hm := h.self_of_nhds.2
  have h₁ := (hQ _ ⟨hp, hm right_mem_uIcc⟩).comp (analyticAt_id.prod hb)
  have h₀ := (hQ _ ⟨hp, hm left_mem_uIcc⟩).comp (analyticAt_id.prod ha)
  refine (h₁.sub h₀).congr ?_
  filter_upwards [ho.mem_nhds hp, h] with y hy hd
  exact (integral_eq_of_contDiffOn hf hy hd.1 hd.2).symm

end SectionConjecture.LogBound.PlaneAnchor.Arc
