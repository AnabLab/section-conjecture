import SectionConjecture.LogBound.IntegralFrames.Operator
import SectionConjecture.LogBound.IntegralFrames.Retain

/-!
# One dyadic frame at the receiving place

Section 18 and Lemma 21.5 (`lem:fixD`). Use marked unit
endpoints 2 and 1, with an arbitrary extra mode space.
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
open LocalTaylor LocalFourier
open scoped Classical

variable {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}
  (p : GL s.Wire (ZMod (2 ^ k)) →* Equiv.Perm L)
  {a b : EndpointRoots s c i (2 ^ k)} {ζ : ℂ}

/-- At an odd place every dyadic level is tame. -/
theorem tame (k : ℕ) (h₂ : ν (2 : ℂ) = 1) : ν ((2 ^ k : ℕ) : ℂ) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, h₂, one_pow]

/-- The group and its permutation action are chosen before the
numbers of Taylor slots. Both matrices use this one list. -/
theorem dyadic (h₂ : ν (2 : ℂ) = 1) (hζ : IsPrimitiveRoot ζ (2 ^ k))
    (ha : a.Settled ν ζ) (hb : b.Settled ν ζ)
    (hx : a.r i ^ (2 ^ k) = 2) (hy : b.r i ^ (2 ^ k) = 1)
    (n : ℕ) (B : Type) [DecidableEq B] :
    let g := rootTransport n p ζ a b
    Collected (action p c i) (retain B (reorder g.val)) ∧
      Collected (action p c i) (retain B (reorder g⁻¹.val)) := by
  obtain ⟨f, r⟩ := both ha (by rw [hx]; exact h₂) hζ (tame k h₂) p hb
    (by rw [hy, map_one]) n
  exact ⟨retained f, retained r⟩

end
end SectionConjecture.LogBound.IntegralFrames
