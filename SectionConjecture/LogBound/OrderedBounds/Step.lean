import SectionConjecture.LogBound.OrderedBounds.Norm
import SectionConjecture.LogBound.OrderedBounds.Cost
import SectionConjecture.LogBound.TorusCovariance.Port
import SectionConjecture.LogBound.TransportBounds.Transport

/-!
# Cost of one ordered scalar step

Section 23 and Appendix `sec:junction`. Control the root
transport in arbitrary endpoint markings at the receiving
place. The auxiliary stationary roots cost nothing.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker


open Polylogarithm FourierFrames TorusActions
variable [UltrametricAbsoluteValue ℂ] {L : Type} [Fintype L] [DecidableEq L]
    {N : ℕ} [NeZero N] {s : Shape} {i : s.Q}
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)
    (c : s.Code) (D : ℕ) {x y : s.Q → ℂˣ}
    (A : Route N i x y)

omit [NeZero N] in
/-- The unit at the centre of the actual endpoint gives
precisely the original torus coordinate. -/
theorem coordinate (a : Endpoint N x) :
    (actual ν c i a).r i ^ N = (x i).val := by
  change (a.r i).val ^ N = _
  rw [← Units.val_pow_eq_pow_val, a.power]

/-- Each endpoint correction has integral entries in both
directions, including all the previous modes. -/
theorem change (a b : Endpoint N x) : Bound (extra p D a b) 0 := by
  rw [← keep_label]
  exact (Bound.perm _).extended _

/-- The basic transport is controlled purely by the two
coordinates and the cutoff. -/
theorem basic (hN : ν (N : ℂ) = 1) (hx : Small ν c i x) (hy : Small ν c i y) :
    Bound (A.basic p ν c D) (cost D (x i) (y i)) := by
  have ht : Radicals.Tame N ν := Or.inr ⟨ultrametric, hN⟩
  have hl := settled ν c i A.left ht hx
  have hr := settled ν c i A.right ht hy
  rw [← A.gen] at hr
  have hζ := IsPrimitiveRoot.coe_units_iff.mpr A.left.primitive
  have h₁ := values (x i) (y i)
  have h₂ := values (y i) (x i)
  rw [swap] at h₂
  rw [Bound, exp_cost]
  exact TransportBounds.both hN hζ hl (positive _ _)
    (by rw [coordinate]; exact h₁.1) (by rw [coordinate]; exact h₁.2) p hr
    (by rw [coordinate]; exact h₂.1) (by rw [coordinate]; exact h₂.2) D

/-- The same estimate applies to arbitrary endpoint markings. -/
theorem step (hN : ν (N : ℂ) = 1) (hx : Small ν c i x) (hy : Small ν c i y)
    (a : Endpoint N x) (b : Endpoint N y) :
    Bound (A.port p ν c D a b) (cost D (x i) (y i)) := by
  simpa only [zero_add, add_zero, Route.port] using
    ((change p D A.right b).mul (basic p c D A hN hx hy)).mul (change p D A.left a).inv

end
end SectionConjecture.LogBound.OrderedBounds
