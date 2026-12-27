import SectionConjecture.LogBound.ReceiverRamp.Specialize
import SectionConjecture.LogBound.TorusActions.NamedRoots

/-!
# Complete a marked point at the scalar junction

Trmark 386–404. Only the point roots and the generator here come
from the named sections. Insert the four stationary constants with
the prescribed repetition, and the two readings of the sampling
variables, after projecting to the receiver level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding
open Coding.OutputJets ShutterMonomials TorusActions

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
    {β θ : K} (U : Marking N D g β θ) (hβ : β ≠ 0) (ψ : K →+* ℂ)
    {V : FI} {y : V.α → ℂˣ} (P : Endpoint N y) (u t : ℂˣ)
    {z : output V → ℂˣ} (hv : U.values hβ ψ P.r u t = z)

/-- Keep the generator of the named point when inserting the extra letters. -/
def withSlots : Endpoint N z where
  ζ := P.ζ
  primitive := P.primitive
  r := U.letters hβ ψ P.r u t
  power := fun j => congrFun hv j

/-- Equality of all components, checking the two letters at two separately.
No stationary root is required for the varying clock or ramp. -/
theorem withSlots_eq (a : Endpoint N z)
    (hζ : a.ζ = P.ζ)
    (hp : ∀ i, a.r (.inl (.inl i)) = P.r i)
    (hc : ∀ i, a.r (fixed V i) = U.constants hβ ψ i)
    (htwo : a.r (.inr 4) = a.r (.inr 1))
    (hu : a.r (.inr 2) = u) (ht : a.r (.inr 0) = t) :
    a = U.withSlots hβ ψ P u t hv := by
  have hr : a.r = U.letters hβ ψ P.r u t := by
    funext j
    rcases j with (j | _) | j
    · exact hp j
    · exact hc 0
    · fin_cases j
      · exact ht
      · exact hc 1
      · exact hu
      · exact hc 2
      · exact htwo.trans (hc 1)
      · exact hc 3
  cases a with
  | mk ζ h r hr' =>
    change ζ = P.ζ at hζ
    change r = _ at hr
    subst ζ
    subst r
    rfl

end
end SectionConjecture.LogBound.ShutterRoots.Marking
