import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A common implicit function for the marked chart equations

Trmark 453–462. Centre the equations and solve for the linear
part in the unknowns. Give the input weight two and the unknowns
weight one. Every remaining monomial has weight at least two.
After scaling, the coefficients themselves can be used as small
parameters in a single analytic implicit function.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section
open Filter Metric
open scoped ContDiff Topology

variable {I U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Terms after applying the inverse Jacobian. The exponent in
`scale` is the weighted degree minus two. -/
structure Terms (I U V : Type) [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] where
  term : I → U × V → V
  smooth : ∀ i, ContDiffAt ℂ ω (term i) 0
  degree : I → ℕ
  scale : ∀ (i : I) (r : ℂ) x y,
    term i (r ^ 2 • x, r • y) = r ^ (degree i + 2) • term i (x, y)

namespace Terms

variable [Fintype I] (M : Terms I U V)

/-- The implicit system is `y = M.eval c x y`. -/
def eval (c : I → ℂ) (x : U) (y : V) : V := ∑ i, c i • M.term i (x, y)

private theorem centre (c : I → ℂ) : M.eval c 0 0 = 0 := by
  have h (i : I) : M.term i (0, 0) = 0 := by simpa using M.scale i 0 0 0
  simp [eval, h]

private def residual (p : ((I → ℂ) × U) × V) : V := p.2 - M.eval p.1.1 p.1.2 p.2

private theorem regular : ContDiffAt ℂ ω M.residual 0 := by
  unfold residual eval
  refine contDiffAt_snd.sub (ContDiffAt.sum fun i _ => ?_)
  have ht : ContDiffAt ℂ ω (fun p : ((I → ℂ) × U) × V => M.term i (p.1.2, p.2)) 0 :=
    (M.smooth i).comp (f := fun p : ((I → ℂ) × U) × V => (p.1.2, p.2)) 0
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact ContDiffAt.smul (by fun_prop) ht

private theorem invertible :
    (fderiv ℂ M.residual 0 ∘L ContinuousLinearMap.inr ℂ ((I → ℂ) × U) V).IsInvertible := by
  have hi : HasFDerivAt (fun y : V => (0, y) : V → ((I → ℂ) × U) × V)
      (ContinuousLinearMap.inr ℂ ((I → ℂ) × U) V) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h := (M.regular.differentiableAt (by simp)).hasFDerivAt.comp 0 hi
  have he : M.residual ∘ (fun y => (0, y)) = id := by
    funext y
    simp [residual, eval]
  rw [he] at h
  exact ⟨ContinuousLinearEquiv.refl ℂ V, (h.unique (hasFDerivAt_id _)).symm⟩

variable [CompleteSpace U] [CompleteSpace V]

/-- For all small coefficient vectors and inputs, the solution is
analytic in both, and unique in a fixed ball in the unknowns. -/
private theorem small :
    ∃ ε > (0 : ℝ), ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∃ f : (I → ℂ) × U → V,
      ∀ c : I → ℂ, ‖c‖ < ε → ∀ x : U, ‖x‖ < ε →
        AnalyticAt ℂ f (c, x) ∧ ‖f (c, x)‖ < η ∧
        ∀ y : V, ‖y‖ < η → (y = M.eval c x y ↔ f (c, x) = y) := by
  let f := M.regular.implicitFunction (by simp) M.invertible
  have hf : AnalyticAt ℂ f 0 :=
    (M.regular.contDiffAt_implicitFunction (by simp) M.invertible).analyticAt
  have h0 : f 0 = 0 := M.regular.implicitFunction_apply_self (by simp) M.invertible
  have he : ∀ᶠ p in 𝓝 (0 : ((I → ℂ) × U) × V),
      p.2 = M.eval p.1.1 p.1.2 p.2 ↔ f p.1 = p.2 := by
    filter_upwards [M.regular.eventually_apply_eq_iff_implicitFunction (by simp) M.invertible]
      with p hp
    simpa only [residual, Prod.fst_zero, Prod.snd_zero, centre, sub_zero, sub_eq_zero, f] using hp
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp he
  let η := min r 1
  have hη : 0 < η := lt_min hr zero_lt_one
  have hh : ∀ᶠ p in 𝓝 (0 : (I → ℂ) × U), AnalyticAt ℂ f p ∧ ‖f p‖ < η :=
    hf.eventually_analyticAt.and (hf.continuousAt.norm.eventually
      (gt_mem_nhds (by simpa [h0] using hη)))
  obtain ⟨s, hs, h'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min r s, lt_min hr hs, η, ⟨hη, min_le_right _ _⟩, f, fun c hc x hx => ?_⟩
  have hp : ‖(c, x)‖ < min r s := by rw [Prod.norm_def]; exact max_lt hc hx
  obtain ⟨ha, hb⟩ := h' (show (c, x) ∈ ball 0 s by simpa using (lt_min_iff.mp hp).2)
  refine ⟨ha, hb, fun y hy => @h ((c, x), y) ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact max_lt (lt_min_iff.mp hp).1 (hy.trans_le (min_le_left _ _))

/-- An analytic branch through the centre, uniquely characterized
by the equations within a fixed ball in the unknowns. -/
def Branch (c : I → ℂ) (ρ : ℝ) (f : U → V) : Prop :=
  f 0 = 0 ∧ AnalyticOnNhd ℂ f (ball 0 ρ) ∧
    ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ ball (0 : U) ρ,
      ‖f x‖ < η ∧ ∀ y : V, ‖y‖ < η → (y = M.eval c x y ↔ f x = y)

omit [CompleteSpace U] [CompleteSpace V] in
/-- The values of the branch satisfy the original system. -/
theorem Branch.solve {M : Terms I U V} {c : I → ℂ} {ρ : ℝ} {f : U → V}
    (h : M.Branch c ρ f) {x : U} (hx : x ∈ ball 0 ρ) :
    f x = M.eval c x (f x) := by
  obtain ⟨η, -, hη⟩ := h.2.2
  exact ((hη x hx).2 _ (hη x hx).1).mpr rfl

private def scaled (r : ℂ) (c : I → ℂ) (i : I) := r ^ (M.degree i + 1) * c i

omit [CompleteSpace U] [CompleteSpace V] in
private theorem eval_scale (r : ℂ) (c : I → ℂ) (x : U) (y : V) :
    M.eval c (r ^ 2 • x) (r • y) = r • M.eval (M.scaled r c) x y := by
  unfold eval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.scale, smul_smul, smul_smul, scaled]
  congr 1
  ring

/-- The radius loss is at most cubic in the shrinking parameter.
For `0 < r ≤ 1` and `r < ε`, every coefficient vector of norm less
than `ε / r` has a branch on the ball of radius `r³`. -/
theorem rescale :
    ∃ ε > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 → r < ε →
      ∀ c : I → ℂ, (∀ i, r * ‖c i‖ < ε) → ∃ f, M.Branch c (r ^ 3) f := by
  obtain ⟨ε, hε, η, hη, f, hf⟩ := M.small
  refine ⟨ε, hε, fun r hr hr' hrε c hc => ?_⟩
  let s := (r : ℂ)
  have hs : ‖s‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hne : s ≠ 0 := norm_pos_iff.mp (hs.symm ▸ hr)
  let a := M.scaled s c
  have ha : ‖a‖ < ε := by
    apply (pi_norm_lt_iff hε).mpr
    intro i
    simp only [a, scaled, norm_mul, norm_pow, hs, pow_succ]
    rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hr.le hr')) (hc i)
  let b (x : U) := (s ^ 2)⁻¹ • x
  have hb (x : U) (hx : x ∈ ball (0 : U) (r ^ 3)) : ‖b x‖ < ε := by
    rw [mem_ball, dist_zero_right, show r ^ 3 = r ^ 2 * r by ring] at hx
    rw [show b x = (s ^ 2)⁻¹ • x from rfl, norm_smul, norm_inv, norm_pow, hs,
      inv_mul_lt_iff₀ (by positivity)]
    exact hx.trans (mul_lt_mul_of_pos_left hrε (by positivity))
  let u (x : U) := s • f (a, b x)
  have hz : f (a, 0) = 0 := ((hf a ha 0 (by simpa using hε)).2.2 0
    (by simpa using hη.1)).mp (M.centre a).symm
  refine ⟨u, by simp [u, b, hz], fun x hx => ?_, r * η,
    ⟨mul_pos hr hη.1, (mul_le_of_le_one_left hη.1.le hr').trans hη.2⟩, fun x hx => ?_⟩
  · have h : AnalyticAt ℂ (fun z => (a, b z)) x := by unfold b; fun_prop
    exact analyticAt_const.smul ((hf a ha _ (hb x hx)).1.comp (f := fun z => (a, b z)) h)
  obtain ⟨-, hu, he⟩ := hf a ha _ (hb x hx)
  refine ⟨by rw [show u x = s • f (a, b x) from rfl, norm_smul, hs]
             exact mul_lt_mul_of_pos_left hu hr, fun y hy => ?_⟩
  have h' : ‖s⁻¹ • y‖ < η := by
    rwa [norm_smul, norm_inv, hs, inv_mul_lt_iff₀ hr]
  have he' : M.eval c x y = s • M.eval a (b x) (s⁻¹ • y) := by
    simpa only [smul_inv_smul₀ (pow_ne_zero 2 hne), smul_inv_smul₀ hne, a, b] using
      M.eval_scale s c (b x) (s⁻¹ • y)
  rw [he', ← inv_smul_eq_iff₀ hne, he _ h']
  exact eq_inv_smul_iff₀ hne

omit [CompleteSpace U] [CompleteSpace V] in
/-- A larger exponent on the depth cost just restricts the branch. -/
theorem Branch.restrict {M : Terms I U V} {c : I → ℂ} {ρ ρ' : ℝ} {f : U → V}
    (h : M.Branch c ρ f) (hr : ρ' ≤ ρ) : M.Branch c ρ' f := by
  obtain ⟨h0, ha, η, hη, h⟩ := h
  exact ⟨h0, ha.mono (ball_subset_ball hr), η, hη, fun x hx => h x (ball_subset_ball hr hx)⟩

/-- Exponentially bounded coefficients give a single exponential
radius, chosen before the depth and the individual coefficients. -/
theorem radius {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ c : I → ℂ,
      (∀ i, ‖c i‖ ≤ Real.exp (B * (1 + L))) →
      ∃ f, M.Branch c (Real.exp (-C * (1 + L))) f := by
  obtain ⟨ε, hε, h⟩ := M.rescale
  let A := B + (1 + |Real.log ε|)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨3 * A, by positivity, fun L hL c hc => ?_⟩
  let r := Real.exp (-A * (1 + L))
  have hr : 0 < r := Real.exp_pos _
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hA.le) (by positivity))
  have hs : r * Real.exp (B * (1 + L)) < ε := by
    unfold r
    rw [← Real.exp_add, ← Real.lt_log_iff_exp_lt hε]
    unfold A
    nlinarith [neg_le_abs (Real.log ε), mul_nonneg (abs_nonneg (Real.log ε)) hL]
  have hrε : r < ε := lt_of_le_of_lt
    (le_mul_of_one_le_right hr.le (Real.one_le_exp (by positivity))) hs
  have he : Real.exp (-(3 * A) * (1 + L)) = r ^ 3 := by
    unfold r
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [he]
  exact h r hr hr' hrε c fun i => (mul_le_mul_of_nonneg_left (hc i) hr.le).trans_lt hs

/-- The polynomial case. A term with at least one input, or at
least two unknowns counted with multiplicity, is allowed. -/
def monomials {X Y : Type} [Fintype X] [Fintype Y] (a : I → X → ℕ) (b : I → Y → ℕ)
    (v : I → Y → ℂ) (h : ∀ i, 2 ≤ 2 * (∑ j, a i j) + ∑ j, b i j) :
    Terms I (X → ℂ) (Y → ℂ) where
  term i p := ((∏ j, p.1 j ^ a i j) * (∏ j, p.2 j ^ b i j)) • v i
  smooth i := by fun_prop
  degree i := 2 * (∑ j, a i j) + (∑ j, b i j) - 2
  scale i r x y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Nat.sub_add_cancel (h i), pow_add, pow_mul]
    rw [smul_smul]
    congr 1
    ring

end Terms
end
end SectionConjecture.LogBound.TraceCharts
