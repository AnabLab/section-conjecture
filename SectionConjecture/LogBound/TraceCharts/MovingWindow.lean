import SectionConjecture.LogBound.TraceCharts.MovingVertices
import SectionConjecture.LogBound.TraceCharts.RoomMarks
import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# Separation on the moving polydisk

Trmark 437–466. The line displacement is the power of the root
coordinate. The margin for the other holes therefore suffices for
every root order, including when the root itself is close to one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Polynomial Metric
open Real (exp)

variable {J T : Type} [CommRing T] {D : PuncturedLineData T} {c : J → T} {A L : ℝ}

/-- The margin at all holes except the vertex itself prevents
vanishing of every factor of the localized denominator. -/
theorem VertexBounds.shade_ne {y : T →+* ℂ} (h : VertexBounds c D.holes A L y)
    (j : J) {e : ℕ+} {t : ℂ} (ht : ‖t‖ ^ e.val ≤ exp (-A * (1 + L))) :
    (shade D (c j) e).eval₂ y t ≠ 0 := by
  classical
  rw [eval_shade]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi hzero
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  have hs := h.sep j i hi hne
  rw [map_sub, eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_pow] at hs
  linarith only [hs, ht, Real.exp_pos (-A * (1 + L))]

/-- On an unscaled disk it suffices to control the root itself.
A phase factor of norm at most one also permits stationary vertices. -/
theorem VertexBounds.shade_small {y : T →+* ℂ} (h : VertexBounds c D.holes A L y)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (j : J) (e : ℕ+) {ζ t : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (ht : ‖t‖ ≤ exp (-A * (1 + L))) :
    (shade D (c j) e).eval₂ y (ζ * t) ≠ 0 := by
  have h₁ := (norm_mul ζ t).le.trans ((mul_le_of_le_one_left (norm_nonneg _) hζ).trans ht)
  have h₂ : ‖ζ * t‖ ≤ 1 := h₁.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  exact h.shade_ne j ((pow_le_of_le_one (norm_nonneg _) h₂ e.pos.ne').trans h₁)

namespace RoomMarks

variable {G : Type} [Group G] {F : Torsor D.B G} {e : ℕ+} {j : J}
  (r : Room (c j) F e) {ι : Type} [Fintype ι] {z₀ : ι → ℂ} {ρ : ℝ}

/-- The two scalar arguments may use different scales. At a
stationary vertex the line argument can be identically zero. -/
theorem moving_base {b : ℂ → T →+* ℂ}
    (hb : ∀ s : ℂ, ‖s‖ < exp (-A * (1 + L)) →
      (∀ t, AnalyticAt ℂ (fun z => b z t) s) ∧ VertexBounds c D.holes A L (b s))
    {s t : (ι → ℂ) → ℂ} (hs : AnalyticOnNhd ℂ s (ball z₀ ρ))
    (ht : AnalyticOnNhd ℂ t (ball z₀ ρ))
    (hs' : ∀ z ∈ ball z₀ ρ, ‖s z‖ < exp (-A * (1 + L)))
    (ht' : ∀ z ∈ ball z₀ ρ, ‖t z‖ ^ e.val ≤ exp (-A * (1 + L)))
    (p₀ : r.D →+* ℂ) :
    (∀ z ∈ ball z₀ ρ, (shade D (c j) e).eval₂ (b (s z)) (t z) ≠ 0) ∧
    (∀ f, ContinuousOn (fun z => b (s z) f) (ball z₀ ρ)) ∧
    ∀ f, AnalyticOnNhd ℂ (fun z => baseFamily r (b ∘ s) t p₀ z f) (ball z₀ ρ) := by
  have hshade (z) (hz : z ∈ ball z₀ ρ) :=
    (hb (s z) (hs' z hz)).2.shade_ne j (ht' z hz)
  have ha (z) (hz : z ∈ ball z₀ ρ) (f) :
      AnalyticAt ℂ (fun z => b (s z) f) z :=
    ((hb _ (hs' z hz)).1 f).comp (hs z hz)
  exact ⟨hshade, fun f z hz => (ha z hz f).continuousAt.continuousWithinAt,
    fun f z hz => analyticAt_baseFamily r p₀ (ha z hz) (ht z hz) (hshade z hz) f⟩

end RoomMarks

namespace SampleDisc

open Filter Set
open scoped Topology

variable {ι : Type} (e : ι → ℕ+) (W : ι → ℝ)

/-- Put the actual radius on each angular variable. -/
def scale (i : ι) (z : ι → ℂ) : ℂ := (rad e W i : ℂ) * z i

/-- The complex ray from the centre to an angular sample. -/
def ray (θ : ι → Circle) (τ : ℂ) (i : ι) : ℂ := τ * θ i

theorem scale_ray (i : ι) (θ : ι → Circle) (τ : ℂ) :
    scale e W i (ray θ τ) = τ * tint e W θ i := by
  rw [scale, ray, tint, mul_left_comm]

theorem scale_zero (i : ι) : scale e W i 0 = 0 := by simp [scale]

variable [Fintype ι]

theorem analytic_ray (θ : ι → Circle) : AnalyticOnNhd ℂ (ray θ) (closedBall 0 1) := by
  intro τ _
  exact analyticAt_pi_iff.mpr fun i => by unfold ray; fun_prop

theorem maps_ray (θ : ι → Circle) {ρ : ℝ} (hρ : 1 < ρ) :
    MapsTo (ray θ) (closedBall 0 1) (ball 0 ρ) := by
  intro τ hτ
  rw [mem_ball, dist_pi_lt_iff (zero_lt_one.trans hρ)]
  intro i
  simpa [ray] using (show ‖τ‖ < ρ from (by simpa using hτ : ‖τ‖ ≤ 1).trans_lt hρ)

theorem analytic_scale (i : ι) (z : ι → ℂ) : AnalyticAt ℂ (scale e W i) z := by
  unfold scale
  exact analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt z)

/-- Restrict only the two coordinates used at the vertex. The same
radius works for every phase and every choice of such coordinates. -/
theorem radius (A L : ℝ) :
    ∃ ρ > (1 : ℝ), ∀ z ∈ ball (0 : ι → ℂ) ρ, ∀ i, A * (1 + L) < W i →
      ‖scale e W i z‖ ^ (e i).val < exp (-A * (1 + L)) := by
  have he : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i, A * (1 + L) < W i →
      (rad e W i * r) ^ (e i).val < exp (-A * (1 + L)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : A * (1 + L) < W i
    · have hh : (rad e W i * 1) ^ (e i).val < exp (-A * (1 + L)) := by
        rw [mul_one, rad, ← Real.exp_nat_mul, mul_neg,
          mul_div_cancel₀ _ (by exact_mod_cast (e i).pos.ne'), neg_mul, Real.exp_lt_exp]
        exact neg_lt_neg hi
      exact ((show Continuous (fun r : ℝ => (rad e W i * r) ^ (e i).val) by
        fun_prop).continuousAt.eventually (gt_mem_nhds hh)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (hi h)
  have hi : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, h⟩ := (hi.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ, hρ, fun z hz i hi => ?_⟩
  have hz' : ‖z i‖ < ρ := by simpa using (dist_le_pi_dist z 0 i).trans_lt (mem_ball.mp hz)
  rw [scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rad_pos ..).le]
  exact lt_of_le_of_lt (pow_le_pow_left₀
    (mul_nonneg (rad_pos e W i).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hz'.le (rad_pos ..).le) _) (h i hi)

end SampleDisc

namespace RoomMarks

open SampleDisc

variable {G : Type} [Group G] {F : Torsor D.B G} {j : J}
  {ι : Type} [Fintype ι] {e : ι → ℕ+} {W : ι → ℝ} {σ κ : ι} {ρ : ℝ}

/-- On the enlarged angular polydisk, use the actual sigma sample
and the cusp root, optionally rotated or held at zero. -/
theorem scaled_base {d : ℕ+} (r : Room (c j) F d)
    {b : ℂ → T →+* ℂ}
    (hb : ∀ s : ℂ, ‖s‖ < exp (-A * (1 + L)) →
      (∀ t, AnalyticAt ℂ (fun z => b z t) s) ∧ VertexBounds c D.holes A L (b s))
    (hr : ∀ z ∈ ball (0 : ι → ℂ) ρ, ∀ i, A * (1 + L) < W i →
      ‖scale e W i z‖ ^ (e i).val < exp (-A * (1 + L)))
    (hσ : e σ = 1) (hs : A * (1 + L) < W σ) (hk : A * (1 + L) < W κ)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hd : ζ = 0 ∨ d = e κ) (p₀ : r.D →+* ℂ) :
    let a := b ∘ scale e W σ
    let t := fun z => ζ * scale e W κ z
    (∀ z ∈ ball 0 ρ, (shade D (c j) d).eval₂ (a z) (t z) ≠ 0) ∧
    (∀ f, ContinuousOn (fun z => a z f) (ball 0 ρ)) ∧
    ∀ f, AnalyticOnNhd ℂ (fun z => baseFamily r a t p₀ z f) (ball 0 ρ) := by
  intro a t
  refine moving_base r hb (s := scale e W σ) (t := t)
    (fun z _ => analytic_scale e W σ z)
    (fun z _ => analyticAt_const.mul (analytic_scale e W κ z)) ?_ ?_ p₀
  · intro z hz
    simpa [hσ] using hr z hz σ hs
  · intro z hz
    unfold t
    rcases hd with rfl | rfl
    · simp [zero_pow d.pos.ne', (Real.exp_pos _).le]
    rw [norm_mul]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hζ) _).trans
      (hr z hz κ hk).le

end RoomMarks
end SectionConjecture.LogBound.TraceCharts
