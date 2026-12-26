import SectionConjecture.LogBound.KummerPanel.MobiusArc
import SectionConjecture.LogBound.KummerPanel.SectorSheet

/-!
# The second sector in the original frame cover

An analytic change of the root parameter sends a small punctured
disk into the first disk. Holomorphic continuation gives the same
radius for every function in the frame algebra.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open LaurentSeries Filter
open scoped Topology

variable {B : Type} [CommRing B] {r : ℝ} {l : B →+* ℂ⸨X⸩}
    {m : ℕ+} {p : sector r → B →+* ℂ}

theorem Sheet.represents (hr : 0 < r) (h : Sheet l m p) (b : B) :
    Represents (l b) (rootRad r m) (l b).sumAt := by
  intro w h₀ hw
  obtain ⟨v, hv⟩ := surj_lid (⟨w, h₀, hw⟩ : LaurentSeries.punctured (rootRad r m))
  have eq : q ((scale hr m v).val / (m : ℕ)) = w := by
    change q (v.val * (m : ℕ) / (m : ℕ)) = _
    rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr m.pos.ne')]
    exact congrArg Subtype.val hv
  rw [← eq, (h _ b).sumAt]
  exact h _ b

theorem Sheet.change (hr : 0 < r) (h : Sheet l m p) (y z : ℂ) (j : ℂ⸨X⸩ →+* ℂ⸨X⸩)
    (hj : ∀ ⦃s : ℂ⸨X⸩⦄ ⦃f : ℂ → ℂ⦄, AtZero s f → AtZero (j s) (f ∘ parameter y z m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ he : ∀ w : sector δ, bent y z w.val ∈ sector r,
      Sheet (j.comp l) m (fun w => p ⟨_, he w⟩) := by
  let g := parameter y z m
  have hg : AnalyticAt ℂ g 0 := parameter_analytic ..
  have lim : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [g] using hg.continuousAt.tendsto
  obtain ⟨d, hd, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (lim.eventually (Metric.ball_mem_nhds (0 : ℂ) (rootRad_pos hr m))))
  have maps : Set.MapsTo g (LaurentSeries.punctured d) (LaurentSeries.punctured (rootRad r m)) := by
    intro ξ hξ
    exact ⟨parameter_ne y z m hξ.1, by simpa using (hsmall (show dist ξ 0 < d by simpa using hξ.2)).2⟩
  have hit (w : sector (d ^ (m : ℕ))) : q (w.val / (m : ℕ)) ∈ LaurentSeries.punctured d := by
    refine ⟨q_ne _, lt_of_pow_lt_pow_left₀ (m : ℕ) hd.le ?_⟩
    rw [← norm_pow, q_div_pow]
    exact w.property
  have good (w : sector (d ^ (m : ℕ))) : bent y z w.val ∈ sector r := by
    have h' := (norm_lt_rootRad hr m _).mp (maps (hit w)).2
    unfold g at h'
    rwa [parameter_q, q_div_pow] at h'
  refine ⟨_, pow_pos hd _, good, fun w b => ?_⟩
  have a := h.represents hr b
  have hd' : DifferentiableOn ℂ g (LaurentSeries.punctured d) :=
    fun ξ hξ => (hsmall (by simpa using hξ.2)).1.differentiableAt.differentiableWithinAt
  have hb := (hj (a.atZero (rootRad_pos hr m))).represents
    (a.differentiableOn.comp hd' maps)
  have u := hb (hit w).1 (hit w).2
  rw [Function.comp_apply, parameter_q, (h ⟨_, good w⟩ b).sumAt] at u
  exact u

end SectionConjecture.LogBound.KummerPanel
