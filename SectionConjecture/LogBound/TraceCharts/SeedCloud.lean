import SectionConjecture.LogBound.PriceBounds.OrderCost
import SectionConjecture.LogBound.TraceCharts.SeedBound
import SectionConjecture.LogBound.MovingGates.Meter

/-!
# The stationary seed on the trace scale

Trchoice 89–97 and trmean 217–250. Use the budget from
`stored_seed_uniform`. Its offset can be chosen before the cloud.
Only the pole allowance has a term linear in the moving order.
The power in the definition of `pin` cancels the root order in
the radius, so the coefficient is the physical cusp depth.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open MarkedSystems HodgeBounds PuiseuxBounds Arith Filter
open CompositeHeights (Wage)
open Schanuel.ThermalPrice InternalSheets FullRows PriceRows SignedSamples RowLaws MovingGates
open Real (exp)
open scoped Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- A common coefficient on the whole seed orbit, independent of the
degree of the field of definition, the representation and the labels. -/
theorem seed_cloud {k C V : ℝ} (hk : 2 ≤ k) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (B F : ℝ) :
    ∀ᶠ b in atTop, ∀ (j : ℕ) {D T G : ℝ}, PriceBounds.Orders k b j D T G → G ≤ k ^ 8 →
      ∀ {n : ℕ} {q : ℝ} {c : Parameters} {ι X : Type} [Fintype X] [DecidableEq X]
        (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (x : Arch c b ι)
        (ψ : Unit ↪ m.L) (w : Wage m.K) (p : ℕ) (g : Air Unit qbar X),
        (p : ℝ) ≤ V * (D + T) + F → m.S (ψ ()) ≤ C * k →
        w.b none ((palette m x).1.1.comp m.ι) ≤ B →
        ∀ (hg : Stored m.ι (paid w (m.e ∘ ψ) () p) g)
          (hs : ∀ i, w.a none ((palette m x).1.1.comp m.ι) ≤ m.S (ψ i))
          {d : ℕ} {ζ : m.K} (hζ : IsPrimitiveRoot ζ d) (r : Fin d),
        let y := evalUnit (palette m x).1.1 _ g (absolute_seed_cusp m x hg hs hζ rfl r)
        let R := exp ((1 + 3 * (C * V)) * (units hk b j).R / (units hk b j).lam)
        Op y.val R ∧ Op y⁻¹.val R := by
  filter_upwards [PriceBounds.gate_cost hk (B + C * k * F)] with b hb
  intro j D T G o hG n q c ι X _ _ m x ψ w p g hp hm hw hg hs d ζ hζ r
  obtain ⟨h₁, h₂⟩ := op_evalUnit_seed_cusp m x hg hs hζ rfl r
  have hcost : w.b none ((palette m x).1.1.comp m.ι) + m.S (ψ ()) * p ≤
      (1 + 3 * (C * V)) * (units hk b j).R / (units hk b j).lam := by
    calc
      _ ≤ B + C * k * (V * (D + T) + F) :=
        add_le_add hw (mul_le_mul hm hp (by positivity) (by positivity))
      _ = B + C * k * F + (D + T) * (C * V * k) := by ring
      _ ≤ _ := hb j o hG (mul_nonneg hC hV)
  have hle := Real.exp_le_exp.mpr hcost
  simp only [paid, depth_pin, Function.comp_apply] at h₁ h₂
  exact ⟨h₁.mono hle, h₂.mono hle⟩

/-- The precise pole allowance in `FullRows.stored_seed_uniform`
has the required form with a fixed coefficient at fixed route length. -/
theorem seed_pole_allowance {D T : ℝ} (l c d f : ℕ) (hd : (d : ℝ) ≤ D + T) :
    ((2 * (30 * l * ((c + 1) * d)) + f : ℕ) : ℝ) ≤
      60 * l * (c + 1 : ℝ) * (D + T) + f := by
  push_cast
  calc
    _ = 60 * l * (c + 1 : ℝ) * d + f := by ring
    _ ≤ _ := by gcongr

end SectionConjecture.LogBound.TraceCharts
