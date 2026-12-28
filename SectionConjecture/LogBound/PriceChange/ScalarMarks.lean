import SectionConjecture.LogBound.PriceChange.ArithmeticScalar
import SectionConjecture.LogBound.PriceChange.SeedSlopes

/-!
# One scalar pool across the full marking list

Trchoice §23.1 and trwindow 209–221. Repeating the same scalar
program across an arbitrary finite marking list charges the pool
once, even after including its two coordinates among the other axes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Program

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Puiseux Arith
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open FullRows LeafPlacement LeafGates
open scoped Grid Alphabet Classical

local instance scalarMarksSky : InterpolationSystem := recovery.sky

variable {k η J ε : ℝ} {F : Type} [Field F] [NumberField F]
    (v : Program k η J ε) (φ : F →+* qbar) (n i M : ℕ)
    (A : Type) [Fintype A] {Y : Type} [Fintype Y] [DecidableEq Y]
    (ξ : Bool ↪ Y) (e : Y → ℕ+)

/-- Only the cusp axis can use the scalar pool. The bound is independent
of the number of marks, including the case of an empty marking list. -/
theorem scalarBudget_marks (z : Y) :
    (Finset.univ.sup fun _ : A => (v.scalarBudget φ n i M).rename ξ e).slope z ≤
      if z = ξ false then Emb.mean qbar v.P.w.s.val else 0 := by
  split_ifs with hz
  · subst hz
    refine PriceChange.slope_sup_le_airy _ _ φ (fun _ => v.P.w.s.press φ) v.P.w.s ?_
      fun _ x => v.P.w.s.press_le φ x
    intro _ v₀ σ
    refine le_of_eq ?_
    rw [GrowthBudget.rename_h, pad_apply, scalarBudget, GrowthBudget.dilate_h,
      CuspBudget.wire_h_false]
    rfl
  · refine (PriceChange.slope_sup_le_sum _ _).trans
      (le_of_eq (Finset.sum_eq_zero fun _ _ => ?_))
    by_cases h : z ∈ Set.range ξ
    · obtain ⟨b, rfl⟩ := h
      cases b
      · exact (hz rfl).elim
      · rw [PriceChange.slope_rename, scalarBudget, PriceChange.slope_dilate]
        simp only [GrowthBudget.slope, CuspBudget.wire_zero]
        simp
    · exact PriceChange.slope_rename_off _ _ _ h

end SectionConjecture.LogBound.SeedEstimates.Program
