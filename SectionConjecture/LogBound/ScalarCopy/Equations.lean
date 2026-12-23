import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags

/-!
# Copying the scalar input and the entire output

Lemma 17.3 (`lem:inclusion`). In either filtration of §14 the
extra input equations are homogeneous. The joint output condition
is linear in the extra and the copied coordinates. No matching of
the coefficient lists is imposed on this ambient register.
-/

open OAI.NumberTheory.Transcendence Groups PeriodBounds.FlagInterpolation
open Matrix

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

variable {K I J V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The independent input conditions and the output equations.
I includes the moving list, the equations I and the scalar
polynomial inputs. J comprises C, X, N and the full output O.
The output test may act on all jets, including those above R. -/
structure Equations (K I J V : Type) [Field K] [AddCommGroup V] [Module K V] where
  extra : Tape K I
  shared : Tape K J
  left : ℤ → (I → K) →ₗ[K] V
  right : ℤ → (J → K) →ₗ[K] V
  allowed : ℤ → Submodule K V

namespace Equations

variable (e : Equations K I J V)

/-- Sum of the extra contribution and the identical scalar contribution. -/
def output (i : ℤ) : (I ⊕ J → K) →ₗ[K] V :=
  ((e.left i).coprod (e.right i)).comp
    (LinearEquiv.sumArrowLequivProdArrow I J K K).toLinearMap

/-- Full list before any restriction. -/
def full : Tape K (I ⊕ J) :=
  fun i => pairSpace (e.extra i) (e.shared i) ⊓ (e.allowed i).comap (e.output i)

/-- The copied list, including the output, with only its own terms. -/
def copy : Tape K J := fun i => e.shared i ⊓ (e.allowed i).comap (e.right i)

variable [Fintype J] [DecidableEq J]

/-- Zeroing the omitted inputs leaves exactly the same equations
at each index, including indices where only the output remains. -/
theorem mem_iff (x : J → K) (i : ℤ) :
    matInr I J K *ᵥ x ∈ e.full i ↔ x ∈ e.copy i := by
  rw [matInr_mulVec]
  change (0 ∈ e.extra i ∧ x ∈ e.shared i) ∧ e.left i 0 + e.right i x ∈ e.allowed i ↔
    x ∈ e.shared i ∧ e.right i x ∈ e.allowed i
  simp

/-- Equality of the induced flag on the scalar sublist. -/
theorem induced : pull (matInr I J K) e.full = e.copy := by
  funext i
  ext x
  exact e.mem_iff x i

/-- The flag condition for the integral inclusion. -/
theorem maps : Maps e.copy e.full (matInr I J K) :=
  fun {i x} h => (e.mem_iff x i).mpr h

end Equations

end
end SectionConjecture.LogBound.ScalarCopy
