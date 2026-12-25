import SectionConjecture.LogBound.TorusCovariance.Chain

/-!
# Commuting with the moving change on a single scalar step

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


variable {u : Perm m} (hu : ∀ g, u * p g = p g * u)

/-- Extend a label change keeping one fresh mode fixed. -/
def passive (D : ℕ) (u : Perm m) : Perm (Fin D × m) :=
  (Equiv.refl _).prodCongr u

/-- Extending the permutation and extending its matrix agree. -/
theorem passive_eq (D : ℕ) (u : Perm m) :
    matrix (passive D u) = keep D (matrix u) := by
  apply Units.ext
  change ((Equiv.refl (Fin D)).prodCongr u).pmat ℂ =
    (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ u.pmat ℂ
  rw [Equiv.pmat_prodCongr, Equiv.pmat_refl]

include hu in
/-- Commuting with the original action suffices for any step
between arbitrary endpoint markings, including both end changes. -/
theorem Route.passive_port (v : AbsoluteValue ℂ ℝ) (c : s.Code) (D : ℕ)
    {i : s.Q} {y z : s.Q → ℂˣ} (A : Route n i y z) (a : Endpoint n y)
    (b : Endpoint n z) :
    Commute (matrix (passive D u)) (A.port p v c D a b) := by
  rw [passive_eq, keep_matrix, port]
  have aux {w : s.Q → ℂˣ} (r f : Endpoint n w) :
      Commute (permuteJets D u) (extra p D r f) :=
    (show Commute u (p (between r f)) from hu _).map (permuteJets D)
  apply Commute.mul_right _ (aux _ _).inv_right
  apply Commute.mul_right (aux _ _)
  exact central_gate p (IsPrimitiveRoot.coe_units_iff.mpr A.left.primitive) hu D _ _


end
end SectionConjecture.LogBound.TorusCovariance
