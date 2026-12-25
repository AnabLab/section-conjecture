import SectionConjecture.LogBound.TransportBounds.Fourier
import SectionConjecture.LogBound.TorusCovariance.Parallel

/-!
# Bounds preserved by marking changes and extra modes

Section 23. Track the logarithmic cost in both directions at
the receiving place. Reindexing the labels costs zero.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker

variable [UltrametricAbsoluteValue ℂ] {L : Type} [Fintype L] [DecidableEq L]
    {M U : GL L ℂ} {a b : ℝ}

/-- A logarithmic entry bound in both directions. -/
def Bound (M : GL L ℂ) (a : ℝ) : Prop :=
  EntrywiseNormBound M.val (Real.exp a) ∧ EntrywiseNormBound M⁻¹.val (Real.exp a)

namespace Bound

/-- Exchanging the two directions does not change the bound. -/
theorem inv (h : Bound M a) : Bound M⁻¹ a :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

/-- The cost of the zero-step product. -/
theorem one : Bound (1 : GL L ℂ) 0 := by
  rw [Bound, inv_one, Real.exp_zero]
  exact ⟨.one, .one⟩

/-- Composition adds the logarithmic costs, independently
of the size of the intermediate label set. -/
theorem mul (h : Bound M a) (k : Bound U b) : Bound (M * U) (a + b) := by
  rw [Bound, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Real.exp_add]
  exact ⟨h.1.mul k.1, by rw [mul_comm (Real.exp a)]; exact k.2.mul h.2⟩

/-- Markings act by permutations on every label. -/
theorem perm (g : Equiv.Perm L) : Bound (matrix g) 0 := by
  rw [Bound, ← map_inv, Real.exp_zero]
  exact ⟨TransportBounds.perm g, TransportBounds.perm g⁻¹⟩

/-- Add a mode without changing the cost of earlier steps. -/
theorem extended (h : Bound M a) (D : ℕ) : Bound (keep D M) a := by
  rw [Bound, ← map_inv]
  exact ⟨h.1.one_kronecker, h.2.one_kronecker⟩

end Bound

end
end SectionConjecture.LogBound.OrderedBounds
