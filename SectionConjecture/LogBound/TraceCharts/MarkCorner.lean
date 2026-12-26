import SectionConjecture.LogBound.MovingGates.Price
import SectionConjecture.LogBound.TraceCharts.MarkRay

/-!
# The outer corner for a marked sample

Trmark, evaluation on the moved window. Use the price at Taylor order
zero for both the endpoint and a strictly larger corner. At the sample,
the depth for the cusp is set to its actual value to allow poles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts TraceCharts
open Real (exp log)

variable {J : Type} [Fintype J] [DecidableEq J] {j₀ : J} {e : J → ℕ+}
  {w : Ink J} {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
  {F : Torsor C.B G} {χ : F →+* Puiseux J qbar}

omit [Fintype J] in
private theorem sample_depth {z : J → ℂ} {r : J → ℝ}
    (hz : ∀ j, ‖z j‖ < rad e r j) (hn : z j₀ ≠ 0) :
    ∃ r' : J → ℝ, r ≤ r' ∧ ∀ n, Puiseux.Inside e (pin e j₀ n) r' z := by
  let s := -log ‖z j₀‖ * (e j₀ : ℕ)
  let r' := Function.update r j₀ s
  have ht : 0 < ((e j₀ : ℕ) : ℝ) := by exact_mod_cast (e j₀).pos
  have he : ‖z j₀‖ = rad e r' j₀ := by
    simp only [r', s, rad, Function.update_self, mul_div_cancel_right₀ _ ht.ne',
      neg_neg, Real.exp_log (norm_pos_iff.mpr hn)]
  refine ⟨r', fun j => ?_, fun n => ⟨fun j => ?_, fun j hj => ?_⟩⟩
  · by_cases h : j = j₀
    · subst j
      have hh := hz j₀
      rw [he, rad, rad, Real.exp_lt_exp, neg_lt_neg_iff, div_lt_div_iff_of_pos_right ht] at hh
      exact hh.le
    · simp [r', h]
  · by_cases h : j = j₀
    · exact h.symm ▸ he.le
    · simpa [rad, r', h] using (hz j).le
  · by_cases h : j = j₀
    · exact h.symm ▸ he
    · simp [pin, h] at hj

/-- A single corner works for all functions of a marking. -/
theorem Runs.sample_corner (h : Runs w e j₀ χ) (σ : qbar →+* ℂ)
    {r : J → ℝ} (hr : ∀ j, w.h (Emb.ofCompleted none σ) j < r j)
    {z : J → ℂ} (hz : ∀ j, ‖z j‖ < rad e r j) (hn : z j₀ ≠ 0) :
    ∃ c : J → ℂ, (∀ j, ‖z j‖ < ‖c j‖) ∧
      ∀ y, Absolute σ z (χ y) ∧ Absolute σ c (χ y) := by
  let c : J → ℂ := fun j => rad e r j
  have he (j) : ‖c j‖ = rad e r j := by simp [c, (rad_pos e r j).le]
  obtain ⟨r', hle, hi⟩ := sample_depth hz hn
  refine ⟨c, fun j => (hz j).trans_eq (he j).symm, fun y => ?_⟩
  obtain ⟨t, ht, hy⟩ := h
  obtain ⟨p, o, hp⟩ := hy y
  have hb := hp (Emb.ofCompleted none σ) 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center, Emb.cHom_ofCompleted] at hb
  have hg := hb.quote.bulk.guard
  have ha := hb.quote.pole
  have hc : Puiseux.Inside e (pin e j₀ (0 + p)) r c :=
    ⟨fun j => (he j).le, fun j _ => he j⟩
  exact ⟨hg.absolute ha (hi _) (fun j => (hr j).trans_le (hle j)) () (),
    hg.absolute ha hc hr () ()⟩

end

end SectionConjecture.LogBound.MovingGates
