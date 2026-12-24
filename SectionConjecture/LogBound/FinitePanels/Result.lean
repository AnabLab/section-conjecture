import SectionConjecture.LogBound.FinitePanels.Compare
import SectionConjecture.LogBound.FinitePanels.Factors

/-!
# The finite part of the uniform complex comparison

Appendix A (`prop:ucal`). Take the scalar error on the geometric
reference alone, then the realization error on the corrected
reference. The last transport is included in the common isometry.
Only the test of the selected rotation is used here.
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
    (p : ∀ j, Factors (q.v j)) (e : Fin n ≃ Fin q.n)
    (z : UnitAddTorus (Fin d)) (Q : Operands.{1} n) {δ : ℝ}

    (f : ∀ i, Q.X i → Row (fun j => (p j).program) e i) (u : OperandTests.Points Q)
    (b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg))

/-- The calibrated geometric distance with the scalar endpoint
returned to the output frame of the moving operator. -/
def reading (i : Fin n) : ℝ :=
  dist ((p (q.order (e i)).1).reference (b (q.order (e i)).1)) (f i (u.y i)) / Q.R

/-- The scalar comparison costs just the distance on the scalar
register and has no dependence on the chosen window. -/
theorem calibration {β ρ : ℝ} (D : Fin n → ℝ)
    (hs : Flags.rms (fun i => let j := (q.order (e i)).1
      dist (p j).b (b j) / Q.R) ≤ β)
    (hd : Flags.rms (reading p e Q f u b - D) ≤ ρ) :
    Flags.rms (probe (fun j => (p j).program) e Q f u - D) ≤ β + ρ := by
  let y := probe (fun j => (p j).program) e Q f u
  let y' := reading p e Q f u b
  have h : Flags.rms (y - y') ≤ β := by
    refine le_trans ?_ hs
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity))
    let j := (q.order (e i)).1
    have h : |(y - y') i| ≤ dist (p j).b (b j) / Q.R := by
      unfold y y'
      rw [Pi.sub_apply, probe, reading, ← sub_div, abs_div, abs_of_pos Q.positive, ← (p j).scalar]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) Q.positive.le
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have ht := (Flags.rms_add (y - y') (y' - D)).trans (add_le_add h hd)
  rwa [sub_add_sub_cancel] at ht

/-- Distance compared with the original measurement. The analytic
test is charged once, after averaging all the windows and markings. -/
theorem realization {β ρ η : ℝ} (hδ : 0 ≤ δ) (hR : ∀ j, Q.R = (q.v j).panel.R)
    (hc : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (δ * Q.R) ^ 2)
    (hp : Flags.rms (q.read z) < η)
    (hf : ∀ i, Isometry (f i))
    (hx : ∀ i, f i (u.x i) = left (fun j => (p j).program) e i)
    (D : Fin n → ℝ)
    (hs : Flags.rms (fun i => let j := (q.order (e i)).1
      dist (p j).b (b j) / Q.R) ≤ β)
    (hd : Flags.rms (reading p e Q f u b - D) ≤ ρ) :
    Flags.rms (u.distances - D) < δ + η + (β + ρ) :=
  compare _ e z Q f u hδ hR hc hp hf hx D (calibration p e Q f u b D hs hd)

end
end SectionConjecture.LogBound.FinitePanels
