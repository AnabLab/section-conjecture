import SectionConjecture.LogBound.TorusCovariance.Extras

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

/-- Lift a relabelling of the original inputs, leaving all
earlier Taylor modes unchanged. -/
def repeatOn {L M : Type} (e : L ≃ M × m) (u : Perm m) : Perm L :=
  e.trans (((Equiv.refl M).prodCongr u).trans e.symm)

/-- One splitting of the modes works for all changes from
the scalar representation and its full centralizer. -/
theorem decompose (q : Ordered v o x) :
    ∃ (M : Type) (e : (products p q).labels ≃ M × m),
    (∀ g j, e ((products p q).act g j) = ((e j).1, p g (e j).2)) ∧
    ∀ u, (∀ g, u * p g = p g * u) → (products p q).Passive (repeatOn e u) := by
  induction q with
  | start =>
    refine ⟨Unit, (Equiv.uniqueProd m Unit).symm, fun _ _ => rfl, ?_⟩
    intro u hu
    exact ⟨hu, Commute.one_right _, Commute.one_right _⟩
  | add q i c D A B hx hz ih =>
    obtain ⟨M, e, he, h⟩ := ih
    refine ⟨Fin D × M, ((Equiv.refl (Fin D)).prodCongr e).trans
      (Equiv.prodAssoc _ _ _).symm, ?_, ?_⟩
    · intro g j
      change ((j.1, (e ((products p q).act g j.2)).1),
        (e ((products p q).act g j.2)).2) = ((j.1, (e j.2).1), p g (e j.2).2)
      rw [he]
    · intro u hu
      exact (h u hu).next v c D A B

/-- Unpack all the preceding mode slots. The action of any wire
matrix fixes every mode and acts on the same original labels. -/
theorem modes (q : Ordered v o x) :
    ∃ (M : Type) (e : (products p q).labels ≃ M × m),
    ∀ g j, e ((products p q).act g j) = ((e j).1, p g (e j).2) := by
  obtain ⟨M, e, he, _⟩ := q.decompose p
  exact ⟨M, e, he⟩

end Ordered


end
end SectionConjecture.LogBound.TorusCovariance
