import SectionConjecture.LogBound.TorusLevels.LabelPrices
import SectionConjecture.LogBound.PriceChange.ArithmeticScalar

/-!
# Scalar charge on the raw H calendar

Trchoice 6–9, 61–107. Fix the scalar program and its charge before choosing
a starting day. The same tail works for either slot layout and for every
realization of the number field, including the unobserved labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Program

noncomputable section

open Filter OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Puiseux
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open FullRows LeafPlacement LeafGates MovingGates OperandSheets PriceChange
open scoped Grid Alphabet Classical

local instance seedEntrySky : InterpolationSystem := recovery.sky

/-- The only polar coordinate of the scalar budget is the embedded cusp.
The multiplier installed in the bank can be smaller than the one in the mesh. -/
theorem scalar_entries {k η J α : ℝ} (s : Program k η J α) (j : ℕ) {M : ℕ}
    (fit : ModeEstimates.Fit k η s.ℓ.S M) (rate : s.P.cutback s.d ≤ M)
    (charge : MarkedMesh.charge M η ≤ 1) :
    ∀ᶠ i in atTop, ∀ {A K Y : Type} [Field K] [NumberField K] [Fintype Y]
      (φ : K →+* qbar) (e : Y → ℕ+) (ξ : Bool ↪ Y) (W : Y → ℝ),
      0 ≤ W → e ∘ ξ = CompositeHeights.mesh s.P.e → W (ξ false) = s.ℓ.S false →
      HSlots.EntryCosts (fun _ : A =>
        (s.scalarBudget φ (j + 3) i (s.P.cutback s.d)).rename ξ e) W (ξ false) k i j
          (10 * DiagramBounds.size s.prep.pile) := by
  have hcost : Pool.fee M * η * signal k (j + 3) ≤ 2 * signal k j := by
    rw [← MarkedMesh.charge_eq, ← PassiveWindows.JointCast.native_scale]
    exact mul_le_of_le_one_left (uMac_pos fit.k_gt _).le charge
  filter_upwards [CuspBudget.wire_pit_eventually s.φ s.P s.o s.d M fit (j + 3)] with i hi
  intro A K Y _ _ _ φ e ξ W hW he hc
  let u := s.scalarBudget φ (j + 3) i (s.P.cutback s.d)
  have axis : ∀ y, y ≠ false → u.m y = 0 := by
    intro y hy
    unfold u
    rw [scalarBudget, GrowthBudget.dilate_m]
    simp only [CuspBudget.wire, paidZero, pin, Pi.single_eq_of_ne hy, mul_zero]
  refine ⟨?_, fun _ => GroupBudget.rename_one_axis u ξ e rfl axis, ?_⟩
  · rw [← factors_cast]
    positivity
  intro _
  rw [GroupBudget.pit_rename _ _ he (show W ∘ ξ = W ∘ ξ from rfl)]
  have ht := (VolumeComparison.tick_pos i).le
  have hscaled : VolumeComparison.tick i * u.pit (W ∘ ξ) ≤
      (factors s.prep.pile : ℝ) * (2 * signal k j) := by
    dsimp only [u]
    rw [scalarBudget, GrowthBudget.pit_dilate, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [CuspBudget.wire_pit, Function.comp_apply, hc]
    rw [CuspBudget.wire_pit] at hi
    refine le_trans ?_ (hi.trans hcost)
    have hξ : 0 ≤ s.ℓ.S false := (hW (ξ false)).trans_eq hc
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hξ) ht
    exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ rate) _)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hscaled (by norm_num : (0 : ℝ) ≤ 5)).trans_eq ?_
  rw [factors_cast]
  ring

end
end SectionConjecture.LogBound.SeedEstimates.Program
