import SectionConjecture.LogBound.ReceiverPath.Correspondence

/-!
# Relative products with the two arithmetic markings

Proof-OrdinaryRun §9.3. Keep the left and right arithmetic tuples
as supplied, including their own presentations of the same powers.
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

attribute [local instance] Run.fin Run.dec

variable {x y x' y' : S.Q → ℂˣ} {i : S.Q}

/-- Add a factor evaluated on the actual arithmetic markings on each
list. Both use the original relative port and the previous label action. -/
def append (t : Run S N) (v : AbsoluteValue ℂ ℝ) (c : S.Code) (D : ℕ)
    (A : Route N i x y) (B : Route N i x' y') : Run S N where
  labels := Fin D × t.labels
  act := extend t.act D
  common := A.relPort t.act v c D A.left A.right * keep D t.common
  arc := B.relPort t.act v c D B.left B.right * keep D t.arc

/-- Different presentations of the same markings give identical
relative products. -/
theorem append_eq (t : Run S N) (v : AbsoluteValue ℂ ℝ) (c : S.Code) (D : ℕ)
    {u z : Vertex S N} (E F : Route N i u.y z.y)
    (A : Route N i x y) (B : Route N i x' y')
    (e₀ : E.left = u.first) (e₁ : E.right = z.first)
    (f₀ : F.left = u.second) (f₁ : F.right = z.second)
    (a₀ : Same E.left A.left) (a₁ : Same E.right A.right)
    (b₀ : Same F.left B.left) (b₁ : Same F.right B.right) :
    t.pushRel v c D u z E F = append t v c D A B := by
  unfold Run.pushRel append
  rw [← e₀, ← e₁, ← f₀, ← f₁, Same.port t.act v c D a₀ a₁,
    Same.port t.act v c D b₀ b₁]

/-- A pure relative product from the two lists of initial motions.
At every step there is exactly one fresh mode. -/
def initial (v : AbsoluteValue ℂ ℝ) (P : Endpoint N x) (Q : Endpoint N y) :
    List S.Q → Run S N
  | [] => Run.start pc
  | j :: l => append (initial v P Q l) v 0 1 (enter P l.toFinset j) (enter Q l.toFinset j)

theorem initial_eq (u : Vertex S N) (P : Endpoint N x) (Q : Endpoint N y)
    (ha : Same u.first P) (hb : Same u.second Q) (l : List S.Q) :
    (chain u ν (fun _ => 1) l).relProducts pc = initial pc ν P Q l := by
  have h₁ := ha.values
  have h₂ := hb.values
  subst x y
  rw [← ha.eq, ← hb.eq]
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [chain_succ, initial]
    rw [ih]
    rfl

/-- The product on the two arithmetic lists, including the ramp. -/
def pair (v : AbsoluteValue ℂ ℝ) (l : List S.Q)
    (c : S.Code) (D : ℕ) (A : Route N i x y) (B : Route N i x' y') : Run S N :=
  append (initial pc v A.left B.left l) v c D A B

end
end SectionConjecture.LogBound.ReceiverPath
