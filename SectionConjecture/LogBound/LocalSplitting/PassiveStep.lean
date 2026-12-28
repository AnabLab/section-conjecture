import SectionConjecture.LogBound.LocalSplitting.ReceiverInputs

/-!
# Displacement of the passive coordinates in the receiver chart

Trmark 119–174. Only the ordinary coordinates move here. The
sample and the cusp have their own radii and their own root orders.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open Real (exp)

variable {S : Bottom} {W : Coords S} {J I : Type} [Fintype J] [Fintype I]
    {d : Axes J} {E : IntermediateField ℚ qbar} {u : Axes.Inputs d E I}
    {τ : qbar →+* ℂ} {z : J → ℂ} {D C : ℝ}

/-- Bound the displacement used in the motion on an issued table.
There is no dimension factor, including when the passive tuple is empty. -/
theorem Within.passive_step
    (hw : Within (Emb.ofCompleted none τ) z u (chartDepth I C D)) (hD : 0 ≤ D)
    (f : Axes.Increments W I)
    (hf : ∀ j ∈ Axes.moved W, ∀ i ∈ (f.val j).support,
      (Emb.ofCompleted none τ).abv ((f.val j).coeff i) ≤ exp (C * ∑ k, (i k : ℝ)))
    (x₀ x₁ : Fin W.g → ℂ)
    (move : ∀ i, x₁ i = x₀ i + subPt (u.plug f) τ z (some i.succ)) :
    dist x₁ x₀ ≤ exp (-D) := by
  classical
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
  intro i
  have hj : some i.succ ∈ Axes.moved W := (Axes.mem_moved W _).mpr ⟨nofun, by simp⟩
  obtain ⟨hc, hle⟩ := hw.increment hD f hf hj
  rw [Emb.cHom_ofCompleted] at hc hle
  have ha := (hc.value fun a h k _ => f.nonneg _ hj a h k).1
  rw [Pi.sub_apply, move, add_sub_cancel_left, subPt,
    ite_eq_left (show some i.succ ∈ (u.plug f).moved from hj)]
  exact (norm_tsum_le_tsum_norm ha.summable).trans hle

end SectionConjecture.LogBound.LocalSplitting
