import SectionConjecture.LogBound.TraceCharts.TargetAddition
import SectionConjecture.LogBound.PeriodBoxes.Perturbation

/-!
# Translating the period path

Trperiod 981–1013. The right argument adds its inverse in Lie
coordinates to the ordinary period. For a fixed left point, the
allowed endpoint size is chosen before the root orders. The disk
then works for all choices of phases.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV OAI.NumberTheory.Transcendence Filter Topology Metric
open Projection.Geometry Counterexample.Coordinates Vertical Trace TraceRows PeriodBoxes

variable {g : ℕ}

/-- Addition of the perturbation on the geometric target. -/
theorem pointAt_add_κ {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
    (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
    (q : Origin P.A g) (x δ : Space g) :
    pointAt hincl (targetCart P) q.lie (x + q.κ δ) =
      pointAt hincl (targetCart P) q.lie x + pointOver hincl (targetCart P) (q.ξ δ) := by
  rw [pointAt, map_add, map_add, target_pointOver_add]
  rfl

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} (q : Origin A g)

/-- A single radius for the perturbation works along every holomorphic
left path. -/
theorem differentiableOn_add_κ :
    ∃ ε > (0 : ℝ), ∀ {U : Set ℂ} {l Δ : ℂ → Space g},
      DifferentiableOn ℂ l U → DifferentiableOn ℂ Δ U → (∀ z ∈ U, ‖Δ z‖ < ε) →
      DifferentiableOn ℂ (fun z => l z + q.κ (Δ z)) U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp q.analytic_κ.eventually_analyticAt
  refine ⟨ε, hε, fun hl hΔ hs z hz => (hl z hz).add ?_⟩
  have ha : AnalyticAt ℂ q.κ _ := h (mem_ball_zero_iff.mpr (hs z hz))
  exact ha.differentiableAt.comp_differentiableWithinAt z (hΔ z hz)

/-- The common displacement of the fixed point stays in its prescribed
neighbourhood on an open disk containing zero and one. -/
theorem common_period_disk {a : Space g} {S : Set (Space g)} (hS : S ∈ 𝓝 a) :
    ∃ ε > (0 : ℝ), ∀ e : Fin g → ℕ+, ∃ ρ > (1 : ℝ), ∀ x : Space g, ‖x‖ ≤ ε →
      let p := fun z : ℂ => a + q.κ (fun i => z ^ (e i : ℕ) * x i)
      DifferentiableOn ℂ p (ball 0 ρ) ∧ Set.MapsTo p (ball 0 ρ) S ∧
        p 0 = a ∧ p 1 = a + q.κ x := by
  obtain ⟨b, hb, hdiff⟩ := differentiableOn_add_κ q
  have ht : Tendsto (fun y => a + q.κ y) (𝓝 0) (𝓝 a) := by
    simpa only [q.center, add_zero] using (q.analytic_κ.continuousAt.const_add a).tendsto
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0 : Space g) hb) (ht hS))
  refine ⟨r / 2, half_pos hr, fun e => ?_⟩
  have hρ : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ i, ρ ^ (e i : ℕ) < 2 := by
    refine eventually_all.mpr fun i => ?_
    exact (continuousAt_id.pow (e i : ℕ)).eventually (gt_mem_nhds (by simp))
  have hi : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), 1 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, he⟩ := (hi.and (hρ.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  let Δ (z : ℂ) (i : Fin g) := z ^ (e i : ℕ) * x i
  have hs (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : Δ z ∈ ball (0 : Space g) r := by
    apply mem_ball_zero_iff.mpr
    refine (pi_norm_lt_iff hr).mpr fun i => ?_
    have hlt := (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      (e i : ℕ)).trans_lt (he i)
    unfold Δ
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans hx)
      (by positivity : 0 ≤ ‖z‖ ^ (e i : ℕ))).trans_lt (by
        simpa only [two_mul, add_halves] using mul_lt_mul_of_pos_right hlt (half_pos hr))
  have hd : Differentiable ℂ Δ := by
    refine differentiable_pi.mpr fun i => ?_
    unfold Δ
    fun_prop
  refine ⟨hdiff (differentiableOn_const a) hd.differentiableOn
      (fun z hz => mem_ball_zero_iff.mp (h (hs z hz)).1),
    fun z hz => (h (hs z hz)).2, ?_, ?_⟩
  · simp [zero_pow (PNat.ne_zero _)]
    exact q.center
  · simp

end SectionConjecture.LogBound.TraceCharts
