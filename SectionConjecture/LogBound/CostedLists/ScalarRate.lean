import SectionConjecture.LogBound.PriceChange.FibrePool
import SectionConjecture.LogBound.CostedLists.PacketTable

/-!
# One scalar charge for all seeds of a reading

Trchoice 89–104. For the ordinary packet in `Coverage.assemble` the
scalar axis is shared across all entries, even when the seed varies.
Pay once per seed before repeating the programs at the observed marks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith
open SeedEstimates Transport Adapter MovingGates
open CompositeHeights (Airy)

/-- The entry that pays the sum of the fixed seed charges pays one
majorant for every occurrence, including on the chosen complex place.
The depths may differ between the seeds. -/
theorem scalar_rate {I J L Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    (t : PacketTable I J L) (i : I) (P : Z → Pool) (d R : Z → ℕ) (D : Z → ℝ)
    {κ H : ℝ} (hH : 1 ≤ H) (hr : ∑ z, R z ≤ t.pools i)
    (charged : ∀ z, (P z).Charged (d z) H (R z))
    (localBound : ∀ z (τ : qbar →+* ℂ), (P z).w.s (Emb.ofCompleted none τ) ≤ D z) :
    ∃ A : Airy qbar, (∀ z v, (P z).w.s v ≤ A v) ∧
      (∀ τ : qbar →+* ℂ, A (Emb.ofCompleted none τ) ≤ ∑ z, D z) ∧
      t.rates.Covers κ ((Emb.mean qbar A.val + 1) / H) := by
  refine ⟨Airy.joint Finset.univ (fun z => (P z).w.s), fun z v => ?_, fun τ => ?_, ?_⟩
  · exact Airy.le_joint Finset.univ (fun z => (P z).w.s) v (Finset.mem_univ z)
  · exact Finset.sum_le_sum (fun z _ => localBound z τ)
  · apply t.pool i hH le_rfl
    change Emb.mean qbar (fun v => ∑ z, (P z).w.s.val v) ≤ _
    rw [Emb.mean_sum Finset.univ (fun z => (P z).w.s.val)]
    calc
      _ ≤ ∑ z, R z * H := Finset.sum_le_sum (fun z _ => (charged z).low)
      _ = (↑(∑ z, R z) : ℝ) * H := by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (zero_le_one.trans hH)

end SectionConjecture.LogBound.CostedLists.PacketTable
