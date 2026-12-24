import SectionConjecture.LogBound.FinitePanels.Batch

/-!
# The geometric distance on a finite realization

Appendix A (`eq:realucal` and `prop:ucal`). Use the actual pair
with the common passive factors. Isometry is required only
from the arithmetic register to the augmented one. The geometric
point need not lie in the image.
-/

namespace SectionConjecture.LogBound.FinitePanels

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {P d n : ℕ} {r : Regime} {k : ℝ}

open Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {q : ProductDisks.Grouped r k d}
    (a : ∀ j, Stage (q.v j).panel) (e : Fin n ≃ Fin q.n)
    (z : UnitAddTorus (Fin d)) (Q : Operands.{1} n) {δ : ℝ}

variable (f : ∀ i, Q.X i → Row a e i) (u : OperandTests.Points Q)

/-- Finite target distance after adding the passive factors and
undoing the last isometry on the reference. -/
def probe (i : Fin n) := dist (fixed a e i) (f i (u.y i)) / Q.R

/-- The error in the prescribed geometric distance splits into
the mean cost of finite approximation, one actual book test
and the calibration of its target. The calibration can include
the final scalar error of Appendix A. -/
theorem compare {η ρ : ℝ} (hδ : 0 ≤ δ) (hR : ∀ j, Q.R = (q.v j).panel.R)
    (hc : ∑ j, ((a j).cost z) ^ 2 ≤ q.m * (δ * Q.R) ^ 2)
    (hp : Flags.rms (q.read z) < η)
    (hf : ∀ i, Isometry (f i)) (hx : ∀ i, f i (u.x i) = left a e i)
    (D : Fin n → ℝ) (hD : Flags.rms (probe a e Q f u - D) ≤ ρ) :
    Flags.rms (u.distances - D) < δ + η + ρ := by
  have h : Flags.rms (u.distances - probe a e Q f u) < δ + η := by
    refine lt_of_le_of_lt ?_ (estimate a e z Q hδ hR hc hp)
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity))
    have he : |(u.distances - probe a e Q f u) i| ≤ dist (left a e i) (fixed a e i) / Q.R := by
      rw [Pi.sub_apply, Points.distances, probe, ← sub_div, abs_div, abs_of_pos Q.positive,
        ← (hf i).dist_eq, hx]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) Q.positive.le
    exact sq_le_sq' (abs_le.mp he).1 (abs_le.mp he).2
  have ht := (Flags.rms_add (u.distances - probe a e Q f u) (probe a e Q f u - D)).trans_lt
    (add_lt_add_of_lt_of_le h hD)
  rwa [sub_add_sub_cancel] at ht

end
end SectionConjecture.LogBound.FinitePanels
