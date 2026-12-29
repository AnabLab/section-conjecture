import SectionConjecture.LogBound.ReceiverPath.Vertices

/-!
# Stationary routes in the actual relative products

Proof-OrdinaryRun §9.2. A step arranged at its two vertices
is already stationary if the given routes use exactly those roots.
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

variable {x z o : Vertex S N} {i : S.Q} {c : S.Code} {D : ℕ}

omit [NeZero N] in
private theorem arranged {y y' : S.Q → ℂˣ} (A : Route (s := S) N i y y')
    (h : ∀ j, j ≠ i → y j = y' j) :
    Route.arrange A.left A.right h = A := by
  have hr : (fun j => if j = i then A.right.r j else A.left.r j) = A.right.r := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, A.fixed j hj]
  rcases A with ⟨P, ⟨ζ, hz, f, hp⟩, hPQ, hf⟩
  rw [Route.arrange, Route.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [Endpoint.mk.injEq]
  exact ⟨hPQ, hr⟩

/-- Compute one arranged step in terms of supplied stationary routes.
This transports the entire run, including the labels and their action. -/
theorem step (q : Ordered ν o x) (h : ∀ j, j ≠ i → x.y j = z.y j)
    (hl : Small ν c i x.y) (hr : Small ν c i z.y)
    {x' z' : Vertex S N} {i' : S.Q} {c' : S.Code} {D' : ℕ}
    (A B : Route N i' x'.y z'.y)
    (h₁ : A.left = x'.first) (h₂ : A.right = z'.first)
    (h₃ : B.left = x'.second) (h₄ : B.right = z'.second)
    (hx : x = x') (hz : z = z') (hi : i = i') (hc : c = c') (hd : D = D') :
    (q.step z i c D h hl hr).relProducts pc =
      (q.relProducts pc).pushRel ν c' D' x' z' A B := by
  subst x' z' i' c' D'
  have ha : Route.arrange x.first z.first h = A := by
    rw [← h₁, ← h₂, arranged]
  have hb : Route.arrange x.second z.second h = B := by
    rw [← h₃, ← h₄, arranged]
  unfold Ordered.step
  rw [ha, hb]
  rfl

/-- Changing the presentation of the destination vertex does not
change either matrix, the labels or their action. -/
theorem transport {z' : Vertex S N} (h : z = z') (q : Ordered ν o z) :
    (h ▸ q : Ordered ν o z').relProducts pc = q.relProducts pc := by
  subst z'
  rfl

end
end SectionConjecture.LogBound.ReceiverPath
