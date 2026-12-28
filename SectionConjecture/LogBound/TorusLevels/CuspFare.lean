import SectionConjecture.LogBound.MovingGates.RouteBudget
import SectionConjecture.LogBound.TorusLevels.LabelPrices

/-!
# Pole and slope of one issued gate

Trchoice 34–60. Record the fare before the degree, the number field and the
observation. The cusp is the only pole. In particular, renaming the variables
costs exactly the cusp depth times the number of units, with no order factor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith Filter MarkedCharts MovingGates FullRows
open CompositeHeights (Fare)
open scoped Classical

/-- The ink, fixed part of the pole charge, and places requiring exact zero slopes. -/
structure CuspFare (J : Type) where
  ink : Ink J
  fare : Fare
  zeros : Option Nat.Primes → Finset J

namespace CuspFare

variable {J F : Type} [Field F] [NumberField F] (x : CuspFare J)
  (φ : F →+* qbar) (e : J → ℕ+) (c : J) (l r D : ℕ)

/-- The count for a walk of length l with intermediate jets of degree r times D. -/
def count : ℕ := 2 * (30 * l * ((r + 1) * D)) + x.fare.1

def wage : CompositeHeights.Wage F :=
  let h := x.fare.2.envelope
  mint x.ink φ h.choose h.choose_spec.1 h.choose_spec.2.1

variable [DecidableEq J]

/-- Keep the local zero slopes, in particular the time slope at the reserved prime. -/
def budget : GrowthBudget F e :=
  paidZero (x.wage φ) e c (x.count l r D) x.zeros

theorem pole : (x.budget φ e c l r D).m = pin e c (x.count l r D) := rfl

theorem zero (p : Option Nat.Primes) (σ : F →+* completedAt p) (j : J) (hj : j ∈ x.zeros p) :
    (x.budget φ e c l r D).h p σ j = 0 := ite_eq_left hj

/-- A pointwise estimate at every place. No compactness or acceptance is assumed. -/
theorem local_slope (p : Option Nat.Primes) (σ : qbar →+* completedAt p) (j : J) :
    (x.budget φ e c l r D).h p (σ.comp φ) j ≤ x.ink.s (Emb.ofCompleted p σ) := by
  change zeroOn (x.zeros p) (x.ink.s.press φ (Emb.ofCompleted p (σ.comp φ))) j ≤ _
  by_cases hj : j ∈ x.zeros p
  · rw [zeroOn, ite_eq_left hj]
    exact x.ink.s.nonneg _
  rw [zeroOn_of_not_mem hj]
  exact x.ink.s.press_le_comp φ σ

/-- The mean over places is controlled by the cost of the actual substituted chart. -/
theorem mean_slope (j : J) :
    (x.budget φ e c l r D).slope j ≤ Emb.mean qbar x.ink.s.val :=
  paidZero_slope x.ink φ _ x.fare.2.envelope.choose_spec.1
    x.fare.2.envelope.choose_spec.2.1 e c (x.count l r D) x.zeros j

theorem offset : (x.budget φ e c l r D).offset = ∑' p, x.fare.2.envelope.choose p :=
  paid_offset x.ink φ _ x.fare.2.envelope.choose_spec.1
    x.fare.2.envelope.choose_spec.2.1 e c (x.count l r D)

theorem no_zeros (h : ∀ p, x.zeros p = ∅) :
    x.budget φ e c l r D = paid (x.wage φ) e c (x.count l r D) := by
  refine GrowthBudget.ext rfl rfl ?_
  funext p σ j
  exact zeroOn_of_not_mem (by simp [h] : j ∉ x.zeros p) _

variable [Fintype J]

/-- After renaming into the bank, the only remaining test is scalar. -/
theorem entries {I Y : Type} [Fintype Y] (q : I → CuspFare J)
    (ψ : J ↪ Y) (e' : Y → ℕ+) (S : Y → ℝ) (jc : Y) (hc : ψ c = jc)
    (l' r' D' : I → ℕ) {k C : ℝ} {b j : ℕ} (hC : 0 ≤ C)
    (h : ∀ i, tick b * (5 * (S jc * ((q i).count (l' i) (r' i) (D' i) : ℝ))) ≤
      signal k j * C) :
    EntryCosts (fun i => ((q i).budget φ (e' ∘ ψ) c (l' i) (r' i) (D' i)).rename ψ e')
      S jc k b j C := by
  refine EntryCosts.renamed (J := fun _ : I => J) (fun _ => ψ) (fun _ => c)
    (fun i => (q i).budget φ (e' ∘ ψ) c (l' i) (r' i) (D' i)) hC (fun _ => hc) ?_ ?_
  · intro i y hy
    rw [pole, pin, Pi.single_eq_of_ne hy]
  · intro i
    rw [GrowthBudget.pit, pole, depth_pin, Function.comp_apply, hc]
    exact h i

end CuspFare
end SectionConjecture.LogBound.OperandSheets.HSlots
end
