import SectionConjecture.LogBound.EndpointFlags.ScalarToward
import SectionConjecture.LogBound.MarkedWindows.RelativeSteps

/-!
# The two ramps and their common receiver run

Proof-OrdinaryRun §§1, 7, 9.2. Align on values, keeping both
sets of marked roots through the step to the shutter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverRamp

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance TerminalFrames LocalWeights
open LocalWeights.UltrametricAbsoluteValue MarkedWires EndpointFlags
open scoped Classical

variable {Q : Type} {N : ℕ} {x y : Q → ℂˣ}

/-- Keep the roots and generator of a marking when the underlying
values of the two calculations agree. -/
def identify (h : y = x) (P : Endpoint N y) : Endpoint N x where
  ζ := P.ζ
  primitive := P.primitive
  r := P.r
  power j := (P.power j).trans (congrFun h j)

variable {S : Polylogarithm.Shape} {r : S.Q} {w z : S.Q → ℂˣ}

theorem deep_values (A : Route (s := S) N r w z) :
    Function.update z r (w r) = w := by
  funext j
  by_cases hj : j = r
  · subst j
    rw [Function.update_self]
  · rw [Function.update_of_ne hj, ← A.right.power j, ← A.left.power j, A.fixed j hj]

variable {Z : Systems} {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
  (b : RegisterMatch.Layout Z S I d₀) (G : Region) [HasFullValueGroup]
  {i : S.Q} {x₀ x₁ y₀ y₁ : S.Q → ℂˣ}
  (B : Route (s := b.shape) (2 ^ G.len) r y₀ y₁)
  (A : Route (s := b.shape) (2 ^ G.len) r x₀ x₁)
  (same : y₁ = x₁) (deep : y₀ r = x₀ r) (gen : B.right.ζ = A.right.ζ)
  (c c₁ c₂ : b.shape.Code) (u : ℂˣ) (hu : u ^ 2 ^ G.len = 1)
  (odd : ν (2 : ℂ) = 1) (two : (x₁ i : ℂ) = 2)
  (h₀ : Small ν c r y₀) (h₁ : Small ν c r y₁)
  (left : Small ν c₁ i x₁) (right : Small ν c₁ i (Function.update x₁ i 1))
  (last : Small ν c₂ i (Function.update x₁ i 1))
  {q : ℕ} (e : Fin q ≃ b.shape.Q) (D : ℕ+)

/-- The actual ordered receiver run, retaining the common and arc
roots of the deep value separately and ending at the arc shutter.
Only the powers must agree on the two lists. -/
def toward : ScalarRun.Toward b G c₁ i where
  final := Correction.ofEndpoint A.right u hu c₂ odd left right last two
  aligned := Correction.aligned_ofEndpoint _ _ _ _ _ _ _ _ _
  common := identify same B.right
  ζ := A.right.ζ
  hζ := A.right.primitive
  q := q
  e := e
  a₀ := r
  u₀ := y₀ r
  ρ₁ := B.left.r r
  ρ₂ := A.left.r r
  h₁ := B.left.power r
  h₂ := (A.left.power r).trans deep.symm
  c := c
  D := D
  hz₁ := gen
  hz₂ := rfl
  hl := by
    change Small ν c r (Function.update x₁ r (y₀ r))
    rw [← same, deep_values B]
    exact h₀
  hr := by
    change Small ν c r x₁
    rw [← same]
    exact h₁

end
end SectionConjecture.LogBound.ReceiverRamp
