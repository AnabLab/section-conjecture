import SectionConjecture.LogBound.ReceiverPath.Prefix
import SectionConjecture.LogBound.EndpointFlags.RelativeSquare

/-!
# The final relative step of the shared run

Proof-OrdinaryRun §§9.2–9.3. The two ramp routes use the
different roots selected in the common and arc markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverPath

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm
open TorusActions TorusCovariance InitialMotions EndpointFlags
open Equiv (Perm)
open scoped Classical


/-- Only the ramp root is replaced when passing from the final
marking back to the start of the ramp. -/
def ramp {S : Shape} {N : ℕ} {y : S.Q → ℂˣ} (P : Endpoint N y) (a : S.Q)
    (u r : ℂˣ) (hr : r ^ N = u) : Route (s := S) N a (Function.update y a u) y where
  left := (before P P a u r r hr hr).first
  right := P
  gen := rfl
  fixed _ hj := Function.update_of_ne hj _ _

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

/-- The two products on the original action. There is a single fresh
mode factor for the shared ramp after the pure visits. -/
def combined : Run b.shape (2 ^ G.len) :=
  (pureProduct w pc).pushRel ν w.c w.D (source w) (b.vertex w.common w.final.reference.left)
    (ramp w.common w.a₀ w.u₀ w.ρ₁ w.h₁)
    (ramp w.final.reference.left w.a₀ w.u₀ w.ρ₂ w.h₂)

theorem full_product :
    (w.run.stepsTo w.run.n le_rfl).relProducts pc = combined w pc := by
  obtain ⟨ha, hc, hd⟩ := last_step w
  have hj : w.q < w.run.n := Nat.lt_succ_self _
  change (w.run.stepsTo (w.q + 1) hj).relProducts pc = _
  erw [steps_succ w.run w.q hj,
    step pc _ _ _ _ (ramp w.common w.a₀ w.u₀ w.ρ₁ w.h₁)
      (ramp w.final.reference.left w.a₀ w.u₀ w.ρ₂ w.h₂)
      rfl rfl rfl rfl (source_vertex w) w.run.junction ha hc (congrArg PNat.val hd),
    pure_product]
  rfl

/-- The equality used with the receiver comparison at a fixed page set.
It includes both absolute label sets and the relative matrices. -/
theorem relRun (J : FI) :
    (w.run.shared J).relRun = combined w (act b J.α G) :=
  (transport (act b J.α G) w.run.junction (w.run.stepsTo w.run.n le_rfl)).trans
    (full_product w _)

end
end SectionConjecture.LogBound.ReceiverPath
