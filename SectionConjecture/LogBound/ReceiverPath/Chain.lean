import SectionConjecture.LogBound.ReceiverPath.Stationary

/-!
# One fresh factor from each visited coordinate

Proof-OrdinaryRun §§9.2–9.3. Transport the actual relative
products through the list representation of a prefix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverPath

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open TorusActions TorusCovariance InitialMotions EndpointFlags
open Equiv (Perm)
open scoped Classical

variable {S : Shape} {N : ℕ} [NeZero N] {ν : AbsoluteValue ℂ ℝ}
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (pc : GL S.Wire (ZMod N) →* Perm Λ)

variable (x : Vertex S N) (D : S.Q → ℕ)

private theorem transported {o z z' : Vertex S N} (h : z = z')
    (h' : Ordered ν o z = Ordered ν o z') (q : Ordered ν o z') :
    (h'.mpr q).relProducts pc = q.relProducts pc := by
  subst z'
  rfl

theorem chain_succ (l : List S.Q) (i : S.Q) :
    (chain x ν D (i :: l)).relProducts pc =
      ((chain x ν D l).relProducts pc).pushRel ν 0 (D i)
        (vertex x l.toFinset) (vertex x (insert i l.toFinset))
        (enter x.first l.toFinset i) (enter x.second l.toFinset i) := by
  rw [chain]
  rw [transported pc (congrArg (vertex x) (List.toFinset_cons (a := i) (l := l)))]
  rfl

end
end SectionConjecture.LogBound.ReceiverPath
