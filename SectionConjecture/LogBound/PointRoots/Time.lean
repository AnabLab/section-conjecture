import SectionConjecture.LogBound.PointRoots.Field
import SectionConjecture.LogBound.ReceiverRamp.Slots

/-!
# Time marking from its nonzero specialization

Proof-OrdinaryRun §1. The time on the common side is the
constant chosen in the coefficient field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters

variable {K L : Type} [Field K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (U : Marking N D g β θ) {p : Nat.Primes}
  (σ : K →+* completedAt (some p)) (τ : completedAt (some p) →+* ℂ)
  (z : L → completedAt (some p)) (t : L) (ht : z t ≠ 0)
  {m : ℕ} (hzt : z t ^ m = σ θ)

include hzt ht in
theorem time_ne : U.time ≠ 0 := by
  intro h
  apply pow_ne_zero m ht
  rw [hzt, ← U.clock, h, zero_pow (NeZero.ne N), map_zero]

def atTime : ℂˣ :=
  Units.mk0 (τ (σ U.time)) ((map_ne_zero τ).mpr ((map_ne_zero σ).mpr (U.time_ne σ z t ht hzt)))

theorem atTime_val : (U.atTime σ τ z t ht hzt : ℂ) = τ (σ U.time) := rfl

end
end SectionConjecture.LogBound.ShutterRoots.Marking
