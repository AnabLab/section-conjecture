import SectionConjecture.LogBound.ReceiverPath.Ramp

/-!
# Changing the presentation of a marking

Proof-OrdinaryRun §9.3. Equality of the prescribed roots and
the generator identifies the pure visits and the
relative ports of a ramp.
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

/-- Two presentations of all the same marked roots. Their underlying
tuples can be written using different powers. -/
structure Same {Q : Type} {n : ℕ} {y z : Q → ℂˣ}
    (P : Endpoint n y) (R : Endpoint n z) : Prop where
  gen : P.ζ = R.ζ
  roots : P.r = R.r

variable {y y' z z' : S.Q → ℂˣ} {i : S.Q} {P : Endpoint N y} {P' : Endpoint N y'}
  {A : Route (s := S) N i y z} {A' : Route (s := S) N i y' z'}

omit [NeZero N] in
theorem Same.values (h : Same P P') : y = y' := by
  funext j
  rw [← P.power j, ← P'.power j, h.roots]

omit [NeZero N] in
theorem Same.eq {Q : Endpoint N y} (h : Same P Q) : P = Q := by
  cases P
  cases Q
  rw [Endpoint.mk.injEq]
  exact ⟨h.gen, h.roots⟩

omit [NeZero N] in
/-- A stationary route into a given marking is determined by
the left root on the active coordinate. -/
theorem Same.start {U : Endpoint N z'} (h : Same U A.right) {u r : ℂˣ}
    (hr : r ^ N = u) (h₀ : r = A.left.r i) :
    Same (ramp U i u r hr).left A.left := by
  refine ⟨h.gen.trans A.gen.symm, ?_⟩
  change Function.update U.r i r = A.left.r
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, h₀]
  · rw [Function.update_of_ne hj, h.roots, A.fixed j hj]

/-- Both physical evaluations can be read on the labels of the run. -/
theorem Same.port (v : AbsoluteValue ℂ ℝ) (c : S.Code) (D : ℕ)
    (hl : Same A.left A'.left) (hr : Same A.right A'.right) :
    A.relPort pc v c D A.left A.right = A'.relPort pc v c D A'.left A'.right := by
  have hy := hl.values
  have hz := hr.values
  subst y' z'
  have he : A = A' := by
    cases A
    cases A'
    rw [Route.mk.injEq]
    exact ⟨hl.eq, hr.eq⟩
  rw [he]

end
end SectionConjecture.LogBound.ReceiverPath
