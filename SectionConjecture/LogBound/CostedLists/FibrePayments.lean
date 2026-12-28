import SectionConjecture.LogBound.CostedLists.PacketTable
import SectionConjecture.LogBound.MovingGates.LiftedMajorant

/-!
# Reserve the moving charges over the fixed lifts

Trchoice 89–104. The finite set of lifts and independent seeds
determines the coefficient and degree before any frame is read.
Repetitions among the observations do not enter that sum.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (Airy)
open MovingGates Transport Adapter SeedEstimates

variable {I J L Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    (t : PacketTable I J L) (C : Z → ℝ) (d : Z → ℕ)

/-- Insert the sum over fixed lifts, retaining all the other payments. -/
def withLifts : PacketTable I J (Option L) :=
  { t with
    cost := (Option.elim · ((∑ z, C z) + 1) t.cost)
    power := (Option.elim · (Finset.univ.sup d) t.power) }

variable {k H g : ℝ}

variable (hc : ∀ z, 0 ≤ C z) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (i : I) (p : Pool) {X : ℝ} {depth : ℕ}
    (hXH : X ≤ H) (hp : p.Charged depth X (t.pools i))
    (inv frame : Z → Airy qbar)
    (cost : ∀ z, Emb.mean qbar (inv z).val + Emb.mean qbar (frame z).val ≤
      C z * (1 + Real.log k) ^ d z * H)

include hc hk hH hXH hp cost

/-- Both normalized slopes occur in the same table. The point bound
works for every choice of repetitions on the fixed set of lifts. -/
theorem covered_fibre :
    let r := (t.withLifts C d).rates
    ∃ A : Airy qbar, (∀ z v, inv z v + frame z v ≤ A v) ∧
      r.Covers k ((Emb.mean qbar A.val + 1) / H) ∧
      r.Covers k ((Emb.mean qbar p.w.s.val + 1) / H) := by
  intro r
  obtain ⟨A, ha, bound⟩ := lifted_majorant C d hc hk hH inv frame cost
  let u := t.withLifts C d
  exact ⟨A, ha, u.component none bound, u.pool i hp.budget hXH hp.low⟩

/-- Pay both means at the original common height. The pool can be
charged at a smaller height, for example on the ordinary scale. -/
theorem paid_fibre (h : (t.withLifts C d).rates.Paid k g) :
    ∃ A : Airy qbar, (∀ z v, inv z v + frame z v ≤ A v) ∧
      Emb.mean qbar A.val + 1 ≤ g * H ∧ Emb.mean qbar p.w.s.val + 1 ≤ g * H := by
  obtain ⟨A, ha, point, seed⟩ := t.covered_fibre C d hc hk hH i p hXH hp inv frame cost
  exact ⟨A, ha, h.slope hH point, h.slope hH seed⟩

end SectionConjecture.LogBound.CostedLists.PacketTable
