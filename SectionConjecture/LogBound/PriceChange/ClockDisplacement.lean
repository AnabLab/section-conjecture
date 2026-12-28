import SectionConjecture.LogBound.PriceChange.DisplacementRates
import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# The displacement slope of the H ramp at the clock

On the shared ramp the endpoints use the two deep axes. The only
contribution on the time axis is the displacement attached to that
axis. Read the same entry of the rate table as for its moving wire.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors PointEndpoint LocalSplitting PriceChange
open CompositeHeights (Airy)
open scoped Grid Alphabet Classical

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire b ℓ σ) {K : Type} [Field K] [NumberField K]
    (ψ : K →+* qbar) (D : ℕ)
    {J L : Type} (j : p.A ↪ J) (t : J ↪ L) (e : L → ℕ+)

open CostedLists

/-- Restrict the bound to the inverse image of one coordinate. A
coordinate outside the image contributes zero, including at infinity. -/
theorem displacement_axis (y : L) (A : Airy qbar)
    (h : ∀ x : p.A, j.trans t x = y → ∀ v : Emb qbar,
      x ∉ p.zeroSlots v.base → p.v.s v ≤ A v)
    {rt : PacketRates} {k : ℝ} (price : rt.Covers k ((Emb.mean qbar A.val + 1) / 1)) :
    rt.Covers k (((p.wireBudget ψ D).rename (j.trans t) e).slope y + 1) := by
  have bound := slope_sup_le_airy
    (fun _ : Unit => (p.wireBudget ψ D).rename (j.trans t) e) y ψ (fun _ => A.press ψ) A
    (by
      intro _ v τ
      rw [GrowthBudget.rename_h]
      by_cases hy : y ∈ Set.range (j.trans t)
      · obtain ⟨x, rfl⟩ := hy
        rw [pad_apply]
        exact p.wireBudget_h_le ψ D x A (h x rfl) v τ
      · rw [pad_off _ _ hy]
        exact (A.press ψ).nonneg _) (fun _ ξ => A.press_le ψ ξ)
  have hb : ((p.wireBudget ψ D).rename (j.trans t) e).slope y ≤ Emb.mean qbar A.val := by
    simpa using bound
  obtain ⟨i, hi⟩ := price
  rw [div_one] at hi
  exact ⟨i, (add_le_add hb (le_refl 1)).trans hi⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
