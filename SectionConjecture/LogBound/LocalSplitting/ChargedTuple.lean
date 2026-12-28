import SectionConjecture.LogBound.TraceCharts.LetterFares
import SectionConjecture.LogBound.LocalSplitting.CommonTuple

/-!
# Convergence paid by the actual common moving fare

Use the moving component of the renamed budget in the internal
block. The common substitution has no free zero slopes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open CompositeHeights (Airy)
open OperandSheets HSlots
open scoped Classical

variable {I J : Type} [Fintype J] [Fintype I]
  {S : Bottom} {W : Coords S} {M : MarkedChart S} {w : Ink W.Var}
  {Y : Type} {R : Route S Y} {γ : R.Markings M W} {d : Axes J}
  {v : Option Nat.Primes} {K : Type} [Field K] [NumberField K]


/-- The common ink and field premises are precisely the two pieces
retained by issued_fares. The depth premise is FrostTest.shared_half. -/
theorem charged_common (E : IntermediateField ℚ qbar) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    {ω : qbar →+* completedAt v} {z : J → completedAt v} {e : J → ℕ+} {r : J → ℝ}
    (hσ : e d.sigma = 1) (hκ : e d.cusp = M.e) (hz : ∀ j, ‖z j‖ = rad e r j)
    (hδ : ∀ i, 2 * chartDepth I 0 1 ≤ r (δ i))
    (f : Axes.Increments W I) (hf : f.Feasible) (hγ : Lit w R γ)
    (φ : K →+* qbar) (m : CuspFare J) (rate : Airy qbar) (n : ℕ)
    (hm : m.zeros = fun _ => ∅)
    (hi : m.ink = ((Axes.common E e δ hd).plug f).after I w hf.lowest rate n (fun _ => ∅))
    {Z : Type} (ψ : J ↪ Z) (e' : Z → ℕ+) {s t : GrowthBudget K e'} {l k D : ℕ}
    (hb : ((m.budget φ e d.cusp l k D).rename ψ e').merge t ≤ s)
    (hs : ∀ j, s.h v (ω.comp φ) (ψ j) < r j / 2)
    (hF : ∀ i y a, ((γ i).1 y).coeff a ∈ Set.range φ)
    (hU : ∀ j ∈ ((Axes.common E e δ hd).plug f).moved, ∀ a,
      (((Axes.common E e δ hd).plug f).U j).coeff a ∈ Set.range φ) :
    ∀ i y, RunConv ((Axes.common E e δ hd).plug f) ω z ((γ i).1 y) := by
  refine common_on_receiver (v := v) E δ hd hσ hκ hz hδ f hf hγ φ m.ink.s ?_ ?_ hF hU
  · intro o
    rw [hi]
    exact add_le_newRate I w hf.lowest rate n o
  · intro j
    have h := ((GrowthBudget.left_le_merge _ t).trans hb).2.2 v (ω.comp φ) (ψ j)
    rw [GrowthBudget.rename_h, pad_apply,
      m.no_zeros φ e d.cusp l k D (fun v => congrFun hm v)] at h
    exact h.trans_lt (hs j)

end SectionConjecture.LogBound.LocalSplitting
end
