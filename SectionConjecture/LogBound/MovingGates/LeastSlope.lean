import SectionConjecture.LogBound.MovingGates.ChartChange
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget

/-!
# One slope for global and local estimates of the chart increments

Trchoice 46–60. Take the least nonnegative coefficient slope place by
place. This can be done before specifying which embeddings will be
used for the complex estimate. It preserves any adelic budget and
any separate upper bound at a finite or infinite embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates.Axes.Increments

open OAI.NumberTheory.Transcendence Arith PeriodBounds HodgeBounds
open CompositeHeights (Airy)
open MarkedCharts
open Real (exp)
open scoped Classical

variable {S : Bottom} {W : Coords S} {I : Type} [Fintype I] (f : Increments W I)

/-- Feasible scalar rates at one embedding, on just the moved coordinates. -/
def costs (v : Emb qbar) : Set ℝ := {r | 0 ≤ r ∧
    ∀ j ∈ moved W, ∀ a ∈ (f.val j).support,
      v.abv ((f.val j).coeff a) ≤ exp (r * ∑ i, (a i : ℝ))}

theorem costs_closed (v : Emb qbar) : IsClosed (f.costs v) := by
  rw [costs, Set.ofPred_and]
  refine IsClosed.inter (isClosed_le continuous_const continuous_id) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)

theorem costs_bdd (v : Emb qbar) : BddBelow (f.costs v) :=
  ⟨0, fun _ h => h.1⟩

/-- Any one global estimate witnesses that the local infima are attained. -/
def Feasible : Prop := ∃ C : Airy qbar, ∀ v, C v ∈ f.costs v

variable {f} (h : f.Feasible)

namespace Feasible

include h in
theorem attained (v : Emb qbar) : sInf (f.costs v) ∈ f.costs v :=
  (f.costs_closed v).csInf_mem ⟨h.choose v, h.choose_spec v⟩ (f.costs_bdd v)

/-- The price used for both the global and local tests. -/
def lowest : Airy qbar where
  val v := sInf (f.costs v)
  nonneg v := (h.attained v).1
  light := h.choose.light.of_nonneg_of_le (fun v => (h.attained v).1)
    fun v => csInf_le (f.costs_bdd v) (h.choose_spec v)

theorem lowest_le {v : Emb qbar} {r : ℝ} (hr : r ∈ f.costs v) : h.lowest v ≤ r :=
  csInf_le (f.costs_bdd v) hr

theorem bound (v : Emb qbar) : ∀ j ∈ moved W, ∀ a ∈ (f.val j).support,
    v.abv ((f.val j).coeff a) ≤ exp (h.lowest v * ∑ i, (a i : ℝ)) :=
  (h.attained v).2

theorem budget {C : Airy qbar} {H : ℝ} (hc : ∀ v, C v ∈ f.costs v)
    (hb : Emb.Budget C.val H) : Emb.Budget h.lowest.val H :=
  hb.of_le h.lowest.nonneg fun v => h.lowest_le (hc v)

end Feasible
end SectionConjecture.LogBound.MovingGates.Axes.Increments
