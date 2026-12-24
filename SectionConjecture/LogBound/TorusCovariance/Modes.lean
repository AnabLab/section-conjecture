import SectionConjecture.LogBound.TorusCovariance.Chain

/-!
# All mode coordinates stay fixed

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

variable {s : Shape} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open TorusActions
open OAI.NumberTheory.Transcendence.PolyAction


variable {x z : Vertex s n}

variable {v : AbsoluteValue ℂ ℝ} {o : Vertex s n}

attribute [local instance] Run.fin Run.dec

namespace Ordered

/-- Unpack all the preceding mode slots. The action of any wire
matrix fixes every mode and acts on the same original labels. -/
theorem modes (q : Ordered v o x) :
    ∃ (M : Type) (e : (products p q).labels ≃ M × m),
    ∀ g j, e ((products p q).act g j) = ((e j).1, p g (e j).2) := by
  induction q with
  | start => exact ⟨Unit, (Equiv.uniqueProd m Unit).symm, fun _ _ => rfl⟩
  | add q i c D A B hx hz ih =>
    obtain ⟨M, e, he⟩ := ih
    refine ⟨Fin D × M, ((Equiv.refl (Fin D)).prodCongr e).trans
      (Equiv.prodAssoc _ _ _).symm, ?_⟩
    intro g j
    change ((j.1, (e ((products p q).act g j.2)).1),
      (e ((products p q).act g j.2)).2) = ((j.1, (e j.2).1), p g (e j.2).2)
    rw [he]

end Ordered

end
end SectionConjecture.LogBound.TorusCovariance
