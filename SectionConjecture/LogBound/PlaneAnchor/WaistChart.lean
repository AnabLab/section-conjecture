import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path

/-!
# Parametrization of the closed annulus in UV = s

The order of the radial endpoints matches the crossing from the
U end to the V end of the collar.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing
open scoped unitInterval

/-- A compact cylinder with the first coordinate as angular coordinate. -/
theorem waist_chart {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s < r ^ 2) :
    ∃ (b : C(I, ℝ)) (F : C(I × Circle, ℂ × ℂ)),
      b 0 = r ∧ b 1 = s / r ∧ (∀ i, 0 < b i) ∧
      (∀ (i : I) (z : Circle), (F (i, z)).1 = (b i : ℂ) * (z : ℂ)) ∧
      Function.Injective F ∧
      Set.range F = {q : ℂ × ℂ | q.1 * q.2 = (s : ℂ) ∧ ‖q‖ ≤ r} ∧
      (∀ x y : ℂ, ‖x‖ = r → ‖y‖ = r →
        ∃ z : C(I, Circle), F (0, z 0) = (x, (s : ℂ) / x) ∧
          F (1, z 1) = ((s : ℂ) / y, y)) := by
  have hsr : s / r < r := by
    rw [div_lt_iff₀ hr]
    nlinarith
  have hd : 0 < r - s / r := sub_pos.mpr hsr
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  -- the radius of the first coordinate falls linearly from `r` to `s / r`
  let b : C(I, ℝ) := ⟨fun i => r - (i : ℝ) * (r - s / r), by fun_prop⟩
  have hb (i : I) : b i = r - (i : ℝ) * (r - s / r) := rfl
  have hb_le (i : I) : b i ≤ r := by
    have := mul_nonneg i.2.1 hd.le
    rw [hb]
    linarith
  have hb_ge (i : I) : s / r ≤ b i := by
    have := mul_le_mul_of_nonneg_right i.2.2 hd.le
    rw [hb]
    linarith
  have hb0 (i : I) : 0 < b i := (div_pos hs hr).trans_le (hb_ge i)
  have hbc (p : I × Circle) : (b p.1 : ℂ) * (p.2 : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hb0 p.1).ne') (Circle.coe_ne_zero _)
  let F : C(I × Circle, ℂ × ℂ) :=
    ⟨fun p => ((b p.1 : ℂ) * (p.2 : ℂ), (s : ℂ) / ((b p.1 : ℂ) * (p.2 : ℂ))), by
      have hc : Continuous fun p : I × Circle => (b p.1 : ℂ) * (p.2 : ℂ) := by fun_prop
      exact hc.prodMk (continuous_const.div₀ hc hbc)⟩
  have hF (i : I) (z : Circle) :
      F (i, z) = ((b i : ℂ) * (z : ℂ), (s : ℂ) / ((b i : ℂ) * (z : ℂ))) := rfl
  have hnorm (i : I) (z : Circle) : ‖(b i : ℂ) * (z : ℂ)‖ = b i := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hb0 i)]
  refine ⟨b, F, by simp [hb], by simp [hb], hb0, fun i z => rfl, ?_, ?_, ?_⟩
  · -- the norm of the first coordinate recovers the radius, hence the parameter
    rintro ⟨i, z⟩ ⟨i', z'⟩ hp
    have h1 : (b i : ℂ) * (z : ℂ) = (b i' : ℂ) * (z' : ℂ) := congrArg Prod.fst hp
    have hbi : b i = b i' := by rw [← hnorm i z, h1, hnorm]
    rw [hb, hb] at hbi
    have hii : i = i' := Subtype.ext (mul_right_cancel₀ hd.ne' (by linarith))
    subst hii
    rw [Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hb0 i).ne') h1)]
  · ext q
    simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨i, z, rfl⟩
      rw [hF]
      refine ⟨mul_div_cancel₀ _ (hbc (i, z)), ?_⟩
      rw [Prod.norm_mk, norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      refine max_le (hb_le i) ?_
      rw [div_le_iff₀ (hb0 i)]
      have := hb_ge i
      rw [div_le_iff₀ hr] at this
      linarith
    · -- on `UV = s` the norm bound pins the radius of the first coordinate to `[s / r, r]`
      rintro ⟨hq, hqn⟩
      have hq1 : q.1 ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at hq
        exact hs' hq.symm
      have ha0 : 0 < ‖q.1‖ := norm_pos_iff.mpr hq1
      have hn : ‖q.1‖ * ‖q.2‖ = s := by
        rw [← norm_mul, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      rw [Prod.norm_def] at hqn
      have har : ‖q.1‖ ≤ r := (le_max_left _ _).trans hqn
      have hsa : s / r ≤ ‖q.1‖ := by
        rw [div_le_iff₀ hr]
        calc s = ‖q.1‖ * ‖q.2‖ := hn.symm
          _ ≤ ‖q.1‖ * r := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hqn) ha0.le
      let i : I := ⟨(r - ‖q.1‖) / (r - s / r), div_nonneg (by linarith) hd.le,
        (div_le_one hd).mpr (by linarith)⟩
      have hbi : b i = ‖q.1‖ := by
        rw [hb]
        change r - (r - ‖q.1‖) / (r - s / r) * (r - s / r) = ‖q.1‖
        rw [div_mul_cancel₀ _ hd.ne']
        ring
      refine ⟨i, Circle.exp (Complex.arg q.1), ?_⟩
      have h1 : (b i : ℂ) * (Circle.exp (Complex.arg q.1) : ℂ) = q.1 := by
        rw [hbi, Circle.coe_exp]
        exact Complex.norm_mul_exp_arg_mul_I q.1
      rw [hF, h1]
      refine Prod.ext rfl ?_
      change (s : ℂ) / q.1 = q.2
      rw [div_eq_iff hq1, ← hq, mul_comm]
  · -- join the two angular endpoints inside the circle
    intro x y hx hy
    have hb0' : b 0 = ‖x‖ := by
      rw [hx, hb]
      simp
    have hb1' : b 1 = s / r := by
      rw [hb]
      simp
    let γ : Path (Circle.exp (Complex.arg x)) (Circle.exp (-Complex.arg y)) :=
      PathConnectedSpace.somePath _ _
    have hx' : (b 0 : ℂ) * (Circle.exp (Complex.arg x) : ℂ) = x := by
      rw [hb0', Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I x
    have hy' : (b 1 : ℂ) * (Circle.exp (-Complex.arg y) : ℂ) = (s : ℂ) / y := by
      have hy0 : y = (r : ℂ) * Complex.exp (Complex.arg y * Complex.I) := by
        rw [← hy]
        exact (Complex.norm_mul_exp_arg_mul_I y).symm
      rw [hb1', Circle.coe_exp]
      conv_rhs => rw [hy0]
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      push_cast
      ring
    refine ⟨γ.toContinuousMap, ?_, ?_⟩
    · change F (0, γ 0) = _
      rw [γ.source, hF, hx']
    · change F (1, γ 1) = _
      rw [γ.target, hF, hy', div_div_cancel₀ hs']

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
