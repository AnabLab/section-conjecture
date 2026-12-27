import SectionConjecture.LogBound.ReceiverPath.Paired

/-!
# The ordered run uses exactly the two arithmetic lists

Proof-OrdinaryRun §9.3. The comparison is made at every allowed
page set and keeps the previous modes passive at each new gate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverPath

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance TerminalFrames LocalWeights
open LocalWeights.UltrametricAbsoluteValue MarkedWires EndpointFlags ReceiverRamp InitialMotions
open Equiv (Perm)
open scoped Classical

variable {S : Polylogarithm.Shape} {Z : Systems} {I : Type} [Fintype I] [DecidableEq I]
  {d₀ : ℕ} {b : RegisterMatch.Layout Z S I d₀} {G : Region} [HasFullValueGroup]
  {i : S.Q} {c : b.shape.Code} (w : ScalarRun.Toward b G c i)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL b.shape.Wire (ZMod (2 ^ G.len)) →* Perm Λ)

variable {x y x' y' : b.shape.Q → ℂˣ}

/-- Identify the full product of the ordered receiver run from the
final markings and the deep roots of the two arithmetic routes. -/
theorem comparison
    (A : Route (s := b.shape) (2 ^ G.len) w.a₀ x y)
    (B : Route (s := b.shape) (2 ^ G.len) w.a₀ x' y')
    (ha : Same w.common A.right) (hb : Same w.final.reference.left B.right)
    (ha₀ : w.ρ₁ = A.left.r w.a₀) (hb₀ : w.ρ₂ = B.left.r w.a₀) :
    combined w pc = pair pc ν (visits w.e w.q) w.c w.D A B := by
  have h₁ : Same (source w).first A.left := ha.start w.h₁ ha₀
  have h₂ : Same (source w).second B.left := hb.start w.h₂ hb₀
  have hp : pureProduct w pc = initial pc ν A.left B.left (visits w.e w.q) :=
    initial_eq pc (source w) A.left B.left h₁ h₂ _
  unfold combined pair
  rw [hp]
  exact append_eq _ _ _ _ _ _ A B rfl rfl rfl rfl h₁ ha h₂ hb

end
end SectionConjecture.LogBound.ReceiverPath
