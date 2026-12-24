import SectionConjecture.LogBound.FinitePanels.Stage
import SectionConjecture.LogBound.WindowErrors.Sum

/-!
# Window estimates in the order of the actual operands

Appendix A, proof of Proposition A.1 (`prop:ucal`). Use the
mean over markings and windows. The private phase is fixed and
the ordering may depend on the arithmetic test.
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

/-- The auxiliary registers are indexed by the marking only. -/
abbrev Row (i : Fin n) := (a (q.order (e i)).1).cell

/-- Actual window after adjoining the fixed passive factors. -/
abbrev left (i : Fin n) : Row a e i :=
  (a (q.order (e i)).1).output (q.order (e i)).2

/-- Target before the final scalar transport on each output. -/
abbrev fixed (i : Fin n) : Row a e i := (a (q.order (e i)).1).reference

/-- Interpolate inside the finite program registers. The full-array
cost is averaged only over markings and the remaining cost is bounded
by the actual test in the book, with no change to its threshold. -/
theorem batch (hδ : 0 ≤ δ) (hR : ∀ j, Q.R = (q.v j).panel.R)
    (hc : ∑ j, ((a j).cost z) ^ 2 ≤ q.m * (δ * Q.R) ^ 2) :
    ∃ f : ∀ i, Row a e i,
      Flags.rms (fun i => dist (left a e i) (f i) / Q.R) ≤ δ ∧
      ∀ i, dist (f i) (fixed a e i) / Q.R ≤ q.read z (e i) := by
  let b := e.trans q.order
  let p := (b ⟨0, Q.pos⟩).2
  let : NeZero q.P := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt).ne'⟩
  choose g hg he using fun j => (a j).row z
  refine ⟨fun i => g (b i).1 (b i).2, ?_, ?_⟩
  · refine Points.allowance (P := Q) hδ (WindowErrors.sum b _ _ ?_ hc)
    intro j
    let D : Fin q.m × Fin q.P → ℝ := fun u => dist ((a u.1).output u.2) (g u.1 u.2)
    change Flags.rms (fun i => D (b (b.symm (j, i)))) ≤ _
    simp only [b.apply_symm_apply]
    exact hg j
  · intro i
    refine le_trans (div_le_div_of_nonneg_right (he (b i).1 (b i).2) Q.positive.le) ?_
    rw [hR (b i).1]
    exact le_rfl

/-- The distance estimate uses just the good-phase condition
of `JointInputs.Replica.display` and the mean full-register cost.
In particular the completed states need not be in the range of
the finite representatives. -/
theorem estimate {η : ℝ} (hδ : 0 ≤ δ) (hR : ∀ j, Q.R = (q.v j).panel.R)
    (hc : ∑ j, ((a j).cost z) ^ 2 ≤ q.m * (δ * Q.R) ^ 2)
    (hp : Flags.rms (q.read z) < η) :
    Flags.rms (fun i => dist (left a e i) (fixed a e i) / Q.R) < δ + η := by
  obtain ⟨f, h, h'⟩ := batch a e z Q hδ hR hc
  let u := fun i => dist (left a e i) (f i) / Q.R
  let v := fun i => dist (f i) (fixed a e i) / Q.R
  have hv : Flags.rms v ≤ Flags.rms (q.read z) := by
    apply Real.sqrt_le_sqrt
    exact (bijection e).bound fun i =>
      pow_le_pow_left₀ (div_nonneg dist_nonneg Q.positive.le) (h' i) 2
  refine lt_of_le_of_lt ?_ ((Flags.rms_add u v).trans_lt (add_lt_add_of_le_of_lt h
    (hv.trans_lt hp)))
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg dist_nonneg Q.positive.le) ?_ 2) (by positivity))
  change _ ≤ dist (left a e i) (f i) / Q.R + dist (f i) (fixed a e i) / Q.R
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) Q.positive.le

end
end SectionConjecture.LogBound.FinitePanels
