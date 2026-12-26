import SectionConjecture.LogBound.ArcGates.Principal
import SectionConjecture.LogBound.ReceiverRamp.Common

/-!
# Receiver magnitude of a based point

Proof-OrdinaryRun §7. The tame principal radical of the
displacement has norm one at a strict receiver value.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverSize

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ArcGates LocalWeights LocalWeights.UltrametricAbsoluteValue

variable [HasFullValueGroup] {K L : Type} [Field K] [CharZero K] [Fintype L]
  {p : Nat.Primes} {N : ℕ} [NeZero N] {e : L → ℕ+} {g : L → ℝ}
  (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)

theorem point (hN : ¬ p.val ∣ N) (hν : ∀ x, ν (τ x) = ‖x‖)
    {f : Puiseux L K} (hf : Based f)
    (H : Bill e (some p) σ g 0 (-10 * wild (some p) N) f)
    (hz : ∀ i, ‖z i‖ < rad e g i) (P : K) {Y : ℂˣ}
    (hY : τ (σ P * eval σ z (radical N f : Puiseux L K)) = Y) :
    ν ((Y ^ N : ℂˣ) : ℂ) = ‖σ (P ^ N)‖ := by
  have hw := LocalEstimates.Facet.wild_coprime hN
  rw [hw, mul_zero] at H
  have hb := branch_eval_radical τ hw hν ultrametric H hf hz
  have hr := Radicals.near_value ultrametric (hb.finite ultrametric)
  rw [Units.val_pow_eq_pow_val, ← hY, map_pow, map_mul, map_mul, hr, mul_one, hν,
    map_pow, norm_pow]

end
end SectionConjecture.LogBound.ReceiverSize
