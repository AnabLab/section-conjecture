import SectionConjecture.LogBound.CostedLists.ScheduledRates
import SectionConjecture.LogBound.PriceChange.DisplacementRates

/-!
# The displacement in the ordinary schedule

Trchoice 34–88. Bound the displacement in the ramp by the same moving
majorant used on the individual axes. The multiplier is the cardinality
of the intermediate wire register, before its embedding in the receiver.
There is no factor for the number of marked occurrences.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (Airy)
open MovingGates Transport Adapter SeedEstimates ArchSlice
open PadicSchanuel.Polylogarithm
open DiagramBounds FourierGates PeriodCalibration

variable {I J L Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    (t : PacketTable I J L) (s : J → Shape) (R : J → ℕ)
    (W : J → Type) [∀ j, Fintype (W j)] (C : Z → ℝ) (d : Z → ℕ)

local notation "total" => ((∑ z, C z) + 1)
local notation "degree" => (Finset.univ.sup d)
local notation "shift" => (fun j => (Fintype.card (W j) : ℝ) * total)

/-- Reserve the sum over the fixed lifts once, and price the displacement
of every ramp by the size of its own wire register. -/
def displaced : PacketTable I J (Option (J ⊕ L)) :=
  (t.scheduled s R shift (fun _ => degree)).withLifts C d

variable {k H : ℝ} (hk : 1 ≤ k) (hH : 1 ≤ H) (hc : ∀ z, 0 ≤ C z)
local notation "rt" => PacketTable.rates (displaced t s R W C d)

include hk hH hc in
/-- One majorant for the moving axes and every occurrence on every
renamed wire. Its numerical bound is retained for the ramp. -/
theorem displaced_axes (inv frame : Z → Airy qbar)
    (cost : ∀ z, Emb.mean qbar (inv z).val + Emb.mean qbar (frame z).val ≤
      C z * (1 + Real.log k) ^ d z * H) :
    ∃ A : Airy qbar, (∀ z v, inv z v + frame z v ≤ A v) ∧
      (rt).Covers k ((Emb.mean qbar A.val + 1) / H) ∧
      (Emb.mean qbar A.val + 1) / H ≤ total * (1 + Real.log k) ^ degree := by
  obtain ⟨A, ha, bound⟩ := lifted_majorant C d hc hk hH inv frame cost
  exact ⟨A, ha, (t.displaced s R W C d).component none bound, bound⟩

include hk hH hc in
/-- Use the rate of the very same wire as in `displacement_bill`.
The last premise is the conclusion of `ordinaryBudget_axis` with
the sum of its displacement slopes divided by the common height. -/
theorem displaced_ramp (j : J) {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire b ℓ σ) {K : Type} [Field K] [NumberField K] (ψ : K →+* qbar) (D : ℕ)
    {Y : Type} [Fintype Y] (a : p.A ↪ W j) (f : W j ↪ Y) (e : Y → ℕ+)
    (A : Airy qbar)
    (h : ∀ x : p.A, ∀ v : Emb qbar, x ∉ p.zeroSlots v.base → p.v.s v ≤ A v)
    (bound : (Emb.mean qbar A.val + 1) / H ≤ total * (1 + Real.log k) ^ degree)
    {v : ℝ} (axis : (v + 1) / H ≤ stationary s R j (rt).mesh +
      (∑ y, ((p.wireBudget ψ D).rename (a.trans f) e).slope y) / H) :
    (rt).Covers k ((v + 1) / H) ∧ (rt).Covers k ((0 + 1) / H) := by
  have pos : 0 < H := zero_lt_one.trans_le hH
  have hc' : 0 ≤ total := add_nonneg (Finset.sum_nonneg fun z _ => hc z) zero_le_one
  have hsum := p.displacement_charge ψ D a f e A h hH hk hc' bound
  have hn : 0 ≤ ∑ y, ((p.wireBudget ψ D).rename (a.trans f) e).slope y :=
    Finset.sum_nonneg fun y _ => ((p.wireBudget ψ D).rename (a.trans f) e).slope_nonneg y
  exact t.scheduled_ramp s R shift (fun _ => degree) C d j hk hH
    (div_nonneg hn pos.le) ((div_le_iff₀ pos).mpr hsum) axis

end SectionConjecture.LogBound.CostedLists.PacketTable
