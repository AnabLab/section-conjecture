import SectionConjecture.LogBound.PlaneAnchor.CrossingFamily
import SectionConjecture.LogBound.PlaneAnchor.RadialProduct
import SectionConjecture.LogBound.PlaneAnchor.TurnLog

/-!
# The radius and all turns of a measured crossing

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Shorten the original
ray once. At each positive time, its lift is the initial lift of the
turn. At the far end the time is unchanged and the sheet increases by
one. All three passages use the same two moving cuts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.CrossingChain

open Filter Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {time logTime : I → ℂ}

namespace Parameters

/-- The logarithm of the chosen positive ray has the required limits.
Its value at the pinched point can be arbitrary. -/
theorem of_positive_ray {w : ℝ} (hw : 0 < w)
    (ht : ∀ i, time i = (i : ℂ) * w)
    (hz : ∀ i, 0 < i → logTime i = (Real.log ((i : ℝ) * w) : ℂ) / spin) :
    Parameters time logTime ∧ time 0 = 0 := by
  have h₀ : time 0 = 0 := by simp [ht]
  have pos (i : I) (hi : 0 < i) : time i ≠ 0 := by
    rw [ht, ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (unitInterval.coe_pos.mpr hi) hw).ne'
  have ct : Continuous time := by
    rw [funext ht]
    fun_prop
  have cz : ContinuousOn (fun i : I => (Real.log ((i : ℝ) * w) : ℂ) / spin) (Ioi 0) := by
    refine ContinuousOn.div_const ?_ _
    refine Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.comp (continuous_subtype_val.mul continuous_const).continuousOn ?_)
    intro i hi
    exact (mul_pos (unitInterval.coe_pos.mpr hi) hw).ne'
  obtain ⟨hr, hi⟩ := Chart.Cuts.Product.positive_log hw hz
    (l := fun _ => (0 : ℂ)) continuousAt_const
  refine ⟨⟨ct, ?_, .inr ⟨h₀, pos, cz.congr (fun i hi => hz i hi), ?_, 0, ?_⟩⟩, h₀⟩
  · intro i hn
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := i)) with e | h
    · subst i
      exact (hn h₀).elim
    have hs : spin ≠ 0 := by simp [spin, Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hz i h, mul_div_cancel₀ _ hs, ← Complex.ofReal_exp,
      Real.exp_log (mul_pos (unitInterval.coe_pos.mpr h) hw), Complex.ofReal_mul, ht]
  · simpa only [add_zero] using hr
  · simpa only [add_zero, Complex.zero_im] using hi

/-- Restrict the given lift itself, retaining the same logarithmic value
at every positive point of the short segment. -/
theorem shorten (h : Parameters time logTime) {ε : I} (hε : 0 < ε) :
    Parameters (fun i => time (ε * i)) (fun i => logTime (ε * i)) := by
  have hc : Continuous (fun i : I => ε * i) := continuous_const.mul continuous_id
  refine ⟨h.cont.comp hc, fun i => h.exp (ε * i), ?_⟩
  rcases h.sheets with ⟨hn, hz⟩ | ⟨h₀, hn, hz, hr, d, hd⟩
  · exact .inl ⟨fun i => hn (ε * i), hz.comp hc⟩
  have ht : Tendsto (fun i : I => ε * i) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h' : Tendsto (fun i : I => ε * i) (𝓝[>] 0) (𝓝 (ε * 0)) :=
        hc.continuousWithinAt.tendsto
      simpa only [mul_zero] using h'
    · filter_upwards [self_mem_nhdsWithin] with i hi
      exact mul_pos hε hi
  exact .inr ⟨by rw [mul_zero, h₀], fun i hi => hn _ (mul_pos hε hi),
    hz.comp hc.continuousOn (fun _ hi => mul_pos hε hi), hr.comp ht, d, hd.comp ht⟩

/-- The positive turn is a smooth-fibre parameter family on every lift. -/
theorem turn {t τ : ℂ} (he : Complex.exp (spin * τ) = t) :
    Parameters (turnParameter t) (fun j : I => τ + (j : ℂ)) := by
  have eq (j : I) : Complex.exp (spin * (τ + (j : ℂ))) = turnParameter t j := by
    change Complex.exp (spin * (τ + (j : ℂ))) = t * Complex.exp (spin * (j : ℂ))
    rw [mul_add, Complex.exp_add, he]
  refine ⟨(turnParameter t).continuous, fun j _ => eq j, .inl ⟨?_, by fun_prop⟩⟩
  intro j
  rw [← eq j]
  exact Complex.exp_ne_zero _

/-- Any neighbourhood of the node contains every sufficiently short
closed radius together with the full turn at each positive time. -/
theorem short_turn (h : Parameters time logTime) (h₀ : time 0 = 0)
    {U : Set ℂ} (hu : U ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε in 𝓝[>] (0 : I), 0 < ε ∧
      Parameters (fun i => time (ε * i)) (fun i => logTime (ε * i)) ∧
      (∀ i, time (ε * i) ∈ U) ∧
      ∀ i, 0 < i → time (ε * i) ≠ 0 ∧
        Parameters (turnParameter (time (ε * i))) (fun j : I => logTime (ε * i) + (j : ℂ)) ∧
        ∀ j, turnParameter (time (ε * i)) j ∈ U := by
  have pos (i : I) (hi : 0 < i) : time i ≠ 0 := by
    rcases h.sheets with ⟨hn, _⟩ | ⟨_, hn, _⟩
    · exact hn i
    · exact hn i hi
  have near : {i : I | ∀ j, turnParameter (time i) j ∈ U} ∈ 𝓝 0 := by
    have ht := h.cont.tendsto 0
    rw [h₀] at ht
    exact ht.eventually (eventually_turnParameter (P := fun z => z ∈ U) hu)
  obtain ⟨c, hc, sub⟩ := (nhds_bot_basis (α := I)).mem_iff.mp near
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
  have small (i j : I) : turnParameter (time (ε * i)) j ∈ U :=
    sub (show ε * i < c from unitInterval.mul_le_left.trans_lt hε.2) j
  refine ⟨hε.1, h.shorten hε.1, fun i => ?_, fun i hi => ?_⟩
  · simpa only [turnParameter_zero] using small i 0
  · have hn := pos _ (mul_pos hε.1 hi)
    exact ⟨hn, turn (h.exp _ hn), small i⟩

end Parameters

end SectionConjecture.LogBound.PlaneAnchor.Node.CrossingChain
