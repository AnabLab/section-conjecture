import SectionConjecture.LogBound.IntegralFrames.Entries
import SectionConjecture.LogBound.IntegralFrames.Order

/-!
# Integral group-algebra expansions of the actual Taylor transport

Lemma 21.5 (`lem:fixD`). Use one term per element of
the return group, independent of the order and the number
of repeated finite labels. The result includes the inverse.
-/

namespace SectionConjecture.LogBound.IntegralFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open Matrix
variable [UltrametricAbsoluteValue ℂ]
variable {ζ : ℂ} {a : EndpointRoots s c i N}
    (ha : a.Settled ν ζ) (hu : ν (a.r i ^ N) = 1)
    (hζ : IsPrimitiveRoot ζ N) (hN : ν (N : ℂ) = 1)

open LocalTaylor LocalFourier
open scoped Classical

variable {L : Type} [Fintype L] [DecidableEq L]
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)

variable {b : EndpointRoots s c i N} (hb : b.Settled ν ζ) (hw : ν (b.r i ^ N) = 1)
include ha hu hζ hN hb hw

/-- The actual ordered product has an integral weight matrix
on the modes for each possible return. -/
theorem forward (n : ℕ) :
    Collected (action p c i) (reorder (rootTransport n p ζ a b).val) := by
  have hx : ν ((b.expand ζ).x - (a.expand ζ).x) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (ultrametric _ _).trans (by rw [ν.map_neg, EndpointRoots.expand_x,
      EndpointRoots.expand_x, hu, hw, max_self])
  rw [rootTransport_val _ _ hζ, transitionMatrix, reorder_mul, reorder_mul,
    translated, truncated, truncated]
  exact ((collected_jet fun j _ => direct hb hw hζ hN p j).mul
    (Collected.modes (action p c i) (shift_bound n hx))).mul
    (collected_jet fun j _ => reverse ha hu hζ hN p j)

/-- The same group acts in both directions. The mode blocks
can be different at the two endpoints. -/
theorem both (n : ℕ) :
    let g := rootTransport n p ζ a b
    Collected (action p c i) (reorder g.val) ∧
      Collected (action p c i) (reorder g⁻¹.val) := by
  intro g
  refine ⟨forward ha hu hζ hN p hb hw n, ?_⟩
  unfold g
  rw [rootTransport_inv _ _ hζ]
  exact forward hb hw hζ hN p ha hu n

end
end SectionConjecture.LogBound.IntegralFrames
