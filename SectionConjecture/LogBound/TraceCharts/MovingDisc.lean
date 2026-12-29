import SectionConjecture.LogBound.TraceCharts.EtaleLift
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Moving discs of points of a moving chart are jointly holomorphic

Part (I4c) of #2120. Let `T` be an étale `R[X]`-algebra (a moving chart, #2903) and `x z` a
holomorphic family of points of `R`. Suppose that for each `z` near `z₀` a family `s ↦ b z s` of
points of `T` above `(x z, s)` is given on one disc `‖s‖ < ρ`, continuous in `s`, and that
`b z 0` is continuous in `z` at `z₀` (for instance `b z 0 = (x z).comp ev` for a section `ev`).
Nothing is assumed about how `b z s` depends on `z` for `s ≠ 0`: the discs may come from an
existence statement for each point separately, with a uniform radius (worker-1's
`moving_radius`, trmark 453–464).

Then `b` is jointly holomorphic in `(z, s)` near every `(z₀, s₀)` of the disc
(`eventually_analyticAt`, `eventually_analyticAt_of_section`). The points `s₀` where this holds
form an open set which contains `0` and is relatively closed in the disc. At each `s₀` the local
lift `EtaleLift.exists_lift` agrees with `b`: along `s` by `EtaleLift.eqOn_of_isPreconnected`,
and along `z` at a nearby good `s₁` by the uniqueness of local lifts.

The family is read on `Option κ → ℂ` (`joint`), with `s = w none`, as in
`EtaleLift.exists_movingLift`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Polynomial

namespace SectionConjecture.LogBound.TraceCharts.MovingDisc

open EtaleLift

variable {κ : Type} [Fintype κ] {R T : Type} [CommRing R] [CommRing T]

omit [Fintype κ] in
theorem extend_eta (w : Option κ → ℂ) : extend (fun k => w (some k)) (w none) = w := by
  funext o
  cases o <;> rfl

omit [Fintype κ] in
theorem continuous_extend_right (z : κ → ℂ) : Continuous fun s : ℂ => extend z s := by
  refine continuous_pi fun o => ?_
  cases o
  · exact continuous_id
  · exact continuous_const

omit [Fintype κ] in
theorem continuous_some : Continuous fun w : Option κ → ℂ => fun k => w (some k) :=
  continuous_pi fun k => continuous_apply (some k)

theorem extend_mem_ball {z z₀ : κ → ℂ} {s s₀ : ℂ} {ε : ℝ} (hz : z ∈ ball z₀ ε)
    (hs : s ∈ ball s₀ ε) : extend z s ∈ ball (extend z₀ s₀) ε := by
  have hε : 0 < ε := pos_of_mem_ball hs
  rw [mem_ball, dist_pi_lt_iff hε]
  intro o
  cases o with
  | none => exact hs
  | some k => exact lt_of_le_of_lt (dist_le_pi_dist z z₀ k) hz

theorem mem_ball_of_extend {w : Option κ → ℂ} {z₀ : κ → ℂ} {s₀ : ℂ} {ε : ℝ}
    (hw : w ∈ ball (extend z₀ s₀) ε) :
    (fun k => w (some k)) ∈ ball z₀ ε ∧ w none ∈ ball s₀ ε := by
  have hε : 0 < ε := pos_of_mem_ball hw
  rw [mem_ball, dist_pi_lt_iff hε] at hw
  refine ⟨?_, hw none⟩
  rw [mem_ball, dist_pi_lt_iff hε]
  exact fun k => hw (some k)

variable {x : (κ → ℂ) → R →+* ℂ} {z₀ : κ → ℂ}

theorem eventually_analyticAt_movingBase
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ r, AnalyticAt ℂ (fun z => x z r) z) (s : ℂ) :
    ∀ᶠ w in 𝓝 (extend z₀ s), ∀ f : R[X], AnalyticAt ℂ (fun w => movingBase x w f) w := by
  have h : Tendsto (fun w : Option κ → ℂ => fun k => w (some k)) (𝓝 (extend z₀ s)) (𝓝 z₀) :=
    continuous_some.tendsto _
  exact (h.eventually hx).mono fun w hw f => analyticAt_movingBase hw f

/-- A family of points indexed by `(z, s)`, read on `Option κ → ℂ` with `s = w none`. -/
def joint (b : (κ → ℂ) → ℂ → T →+* ℂ) (w : Option κ → ℂ) : T →+* ℂ :=
  b (fun k => w (some k)) (w none)

variable [Algebra R[X] T] [Algebra.Etale R[X] T] {ρ : ℝ} {b : (κ → ℂ) → ℂ → T →+* ℂ}

/-- At each point of the disc, `b` is the local lift near `(z₀, s₀)` as soon as `b` is continuous
in `z` at `(z₀, s₁)` for some `s₁` close enough to `s₀`. -/
private theorem step (hx : ∀ᶠ z in 𝓝 z₀, ∀ r, AnalyticAt ℂ (fun z => x z r) z)
    (hb : ∀ᶠ z in 𝓝 z₀, ∀ t, ContinuousOn (fun s => b z s t) (ball 0 ρ))
    (habove : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ ball (0 : ℂ) ρ, ∀ f,
      b z s (algebraMap R[X] T f) = f.eval₂ (x z) s)
    {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) ρ) :
    ∃ ε > 0, ∀ s₁ ∈ ball s₀ ε, (∀ t, ContinuousAt (fun z => b z s₁ t) z₀) →
      ∀ᶠ w in 𝓝 (extend z₀ s₀), ∀ t, AnalyticAt ℂ (fun w => joint b w t) w := by
  obtain ⟨a, ha0, haev, -⟩ := exists_lift (P := R[X]) (eventually_analyticAt_movingBase hx s₀)
    (b z₀ s₀) fun f => habove.self_of_nhds s₀ hs₀ f
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.eventually_nhds_iff_ball.mp haev
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff_ball.mp (hb.and habove)
  obtain ⟨ε₃, hε₃, hε₃'⟩ := Metric.isOpen_iff.mp isOpen_ball s₀ hs₀
  have hε : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  set ε := min ε₁ (min ε₂ ε₃)
  refine ⟨ε, hε, fun s₁ hs₁ hc => ?_⟩
  have hεs : ball s₀ ε ⊆ ball 0 ρ :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hε₃'
  have ha : ∀ z ∈ ball z₀ ε, ∀ s ∈ ball s₀ ε,
      (∀ f, a (extend z s) (algebraMap R[X] T f) = f.eval₂ (x z) s) ∧
        ∀ t, AnalyticAt ℂ (fun w => a w t) (extend z s) := fun z hz s hs =>
    hε₁' _ (extend_mem_ball (ball_subset_ball (min_le_left _ _) hz)
      (ball_subset_ball (min_le_left _ _) hs))
  have hbz : ∀ z ∈ ball z₀ ε, (∀ t, ContinuousOn (fun s => b z s t) (ball 0 ρ)) ∧
      ∀ s ∈ ball (0 : ℂ) ρ, ∀ f, b z s (algebraMap R[X] T f) = f.eval₂ (x z) s := fun z hz =>
    hε₂' z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
  -- for fixed `z`, `b` agrees with the lift along `s` once they agree at one point
  have hslice : ∀ z ∈ ball z₀ ε, ∀ s' ∈ ball s₀ ε, b z s' = a (extend z s') →
      Set.EqOn (fun s => b z s) (fun s => a (extend z s)) (ball s₀ ε) := by
    intro z hz s' hs' h
    refine eqOn_of_isPreconnected (P := R[X]) (convex_ball s₀ ε).isPreconnected
      (fun t => ((hbz z hz).1 t).mono hεs)
      (fun t s hs => (((ha z hz s hs).2 t).continuousAt.comp
        (continuous_extend_right z).continuousAt).continuousWithinAt)
      (fun s hs f => ?_) hs' h
    rw [(hbz z hz).2 s (hεs hs) f, (ha z hz s hs).1 f]
  have h₀ := hslice z₀ (mem_ball_self hε) s₀ (mem_ball_self hε) ha0.symm
  -- along `z` at `s₁`, both are the local lift through `b z₀ s₁`
  have hs₁' : s₁ ∈ ball (0 : ℂ) ρ := hεs hs₁
  obtain ⟨a₁, -, -, huniq⟩ := exists_lift (P := R[X]) (eventually_analyticAt_movingBase hx s₁)
    (b z₀ s₁) fun f => habove.self_of_nhds s₁ hs₁' f
  have e₁ := huniq (fun z => extend z s₁) (fun z => b z s₁) z₀ (continuous_extend s₁).continuousAt
    rfl hc rfl (Filter.mem_of_superset (ball_mem_nhds z₀ hε) fun z hz f => (hbz z hz).2 s₁ hs₁' f)
  have e₂ := huniq (fun z => extend z s₁) (fun z => a (extend z s₁)) z₀
    (continuous_extend s₁).continuousAt rfl
    (fun t => ((ha z₀ (mem_ball_self hε) s₁ hs₁).2 t).continuousAt.comp
      (f := fun z => extend z s₁) (continuous_extend s₁).continuousAt) (h₀ hs₁).symm
    (Filter.mem_of_superset (ball_mem_nhds z₀ hε) fun z hz f => (ha z hz s₁ hs₁).1 f)
  have e₃ : ∀ᶠ z in 𝓝 z₀, b z s₁ = a (extend z s₁) :=
    (e₁.and e₂).mono fun z h => h.1.trans h.2.symm
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp (e₃.and (ball_mem_nhds z₀ hε))
  -- so `b` is the lift on a polydisk around `(z₀, s₀)`
  have hprod : ∀ w ∈ ball (extend z₀ s₀) (min δ ε), joint b w = a w := by
    intro w hw
    obtain ⟨hz, hs⟩ := mem_ball_of_extend hw
    have hzδ := hδ' _ (ball_subset_ball (min_le_left _ _) hz)
    have := hslice _ hzδ.2 s₁ hs₁ hzδ.1 (ball_subset_ball (min_le_right _ _) hs)
    rw [joint]
    conv_rhs => rw [← extend_eta w]
    exact this
  have hev : ∀ᶠ w in 𝓝 (extend z₀ s₀), joint b w = a w :=
    Filter.mem_of_superset (ball_mem_nhds _ (lt_min hδ hε)) hprod
  filter_upwards [haev, eventually_eventually_nhds.mpr hev] with w hw hw' t
  exact (hw.2 t).congr (hw'.mono fun w' h => (RingHom.congr_fun h t).symm)

/-- **A moving disc of points is jointly holomorphic.** Let `x` be holomorphic near `z₀`, and for
`z` near `z₀` let `s ↦ b z s` be continuous on the disc `‖s‖ < ρ`, with points of `T` above
`(x z, s)`. If `b z 0` is continuous in `z` at `z₀`, then `b` is holomorphic in `(z, s)` near
`(z₀, s₀)` for every `s₀` in the disc. -/
theorem eventually_analyticAt (hx : ∀ᶠ z in 𝓝 z₀, ∀ r, AnalyticAt ℂ (fun z => x z r) z)
    (hb : ∀ᶠ z in 𝓝 z₀, ∀ t, ContinuousOn (fun s => b z s t) (ball 0 ρ))
    (habove : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ ball (0 : ℂ) ρ, ∀ f,
      b z s (algebraMap R[X] T f) = f.eval₂ (x z) s)
    (hc0 : ∀ t, ContinuousAt (fun z => b z 0 t) z₀) {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) ρ) :
    ∀ᶠ w in 𝓝 (extend z₀ s₀), ∀ t, AnalyticAt ℂ (fun w => joint b w t) w := by
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (pos_of_mem_ball hs₀)
  let good : Set ℂ := {s | ∀ᶠ w in 𝓝 (extend z₀ s), ∀ t, AnalyticAt ℂ (fun w => joint b w t) w}
  have hopen : IsOpen good := isOpen_iff_mem_nhds.mpr fun s hs =>
    ((continuous_extend_right z₀).tendsto s).eventually (eventually_eventually_nhds.mpr hs)
  have h0 : (0 : ℂ) ∈ good := by
    obtain ⟨ε, hε, h⟩ := step hx hb habove h0ρ
    exact h 0 (mem_ball_self hε) hc0
  have hclosed : closure good ∩ ball 0 ρ ⊆ good := by
    rintro s ⟨hcl, hs⟩
    obtain ⟨ε, hε, h⟩ := step hx hb habove hs
    obtain ⟨s₁, hs₁, hd⟩ := Metric.mem_closure_iff.mp hcl ε hε
    refine h s₁ (by rw [mem_ball, dist_comm]; exact hd) fun t => ?_
    exact (hs₁.self_of_nhds t).continuousAt.comp (f := fun z => extend z s₁)
      (continuous_extend s₁).continuousAt
  exact (convex_ball (0 : ℂ) ρ).isPreconnected.subset_of_closure_inter_subset hopen
    ⟨0, h0ρ, h0⟩ hclosed hs₀

/-- **A moving disc through a section is jointly holomorphic**: as `eventually_analyticAt`, when
the disc starts at the points `(x z).comp ev` of a section `ev` over `X = 0`. -/
theorem eventually_analyticAt_of_section (ev : T →+* R)
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ r, AnalyticAt ℂ (fun z => x z r) z)
    (hb : ∀ᶠ z in 𝓝 z₀, ∀ t, ContinuousOn (fun s => b z s t) (ball 0 ρ))
    (habove : ∀ᶠ z in 𝓝 z₀, ∀ s ∈ ball (0 : ℂ) ρ, ∀ f,
      b z s (algebraMap R[X] T f) = f.eval₂ (x z) s)
    (h0 : ∀ᶠ z in 𝓝 z₀, b z 0 = (x z).comp ev) {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) ρ) :
    ∀ᶠ w in 𝓝 (extend z₀ s₀), ∀ t, AnalyticAt ℂ (fun w => joint b w t) w :=
  eventually_analyticAt hx hb habove (fun t => (hx.self_of_nhds (ev t)).continuousAt.congr
    (h0.mono fun _ h => (RingHom.congr_fun h t).symm)) hs₀

end SectionConjecture.LogBound.TraceCharts.MovingDisc
