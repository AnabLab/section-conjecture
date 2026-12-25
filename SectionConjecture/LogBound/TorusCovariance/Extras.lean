import SectionConjecture.LogBound.TorusCovariance.Passive

/-!
# Commuting with the moving change on the ordered matrices

The assertion on modes in the finite-place calculation of Appendix
`sec:junction` at arbitrary orders.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries
open scoped Kronecker

variable {s : Shape} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open TorusActions
open OAI.NumberTheory.Transcendence.PolyAction

variable {x z : Vertex s n}

variable {v : AbsoluteValue ℂ ℝ} {o : Vertex s n}

attribute [local instance] Run.fin Run.dec


namespace Run

/-- The moving permutation commutes with the current label
action and the two accumulated transports. -/
def Passive (r : Run s n) (u : Perm r.labels) : Prop :=
  (∀ g, u * r.act g = r.act g * u) ∧
    Commute (matrix u) r.common ∧ Commute (matrix u) r.arc

/-- Extend the same moving relabelling past a fresh step. -/
theorem Passive.next {r : Run s n} {u : Perm r.labels} (hu : r.Passive u)
    (v : AbsoluteValue ℂ ℝ) (c : s.Code) (D : ℕ)
    {i : s.Q} (A B : Route n i x.y z.y) :
    (r.push v c D x z A B).Passive (passive D u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    apply Equiv.ext
    intro j
    exact Prod.ext rfl (Equiv.congr_fun (hu.1 g) j.2)
  · apply Commute.mul_right (A.passive_port r.act hu.1 v c D _ _)
    rw [passive_eq]
    exact hu.2.1.map (keep D)
  · apply Commute.mul_right (B.passive_port r.act hu.1 v c D _ _)
    rw [passive_eq]
    exact hu.2.2.map (keep D)

end Run


end
end SectionConjecture.LogBound.TorusCovariance
