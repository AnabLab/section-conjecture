import SectionConjecture.LogBound.ShutterPairs.Collection

/-!
# A specified middle root at the receiver

Proof-ScalarJunction. At the chosen time the middle sheet is
the value of the marked radical of the first shutter motion.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverRamp

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open ShutterPairs ArcGates

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {p : Nat.Primes} (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)
  {θ ρ : K} (hr : ρ ≠ 0) (hρ : ρ ^ N = 1 + θ)
  (hN : ¬ p.val ∣ N) (hθ : ‖σ θ‖ < 1)
  {t : L} {e : L → ℕ+} {g : L → ℝ}
  (ht : z t ^ (e t : ℕ) = σ θ) (hg : 0 ≤ g) (hz : ∀ i, ‖z i‖ < rad e g i)

include hρ hN hθ ht hg hz in
/-- The actual evaluated middle root can differ from one,
although its power is one. -/
theorem mid_power :
    τ (eval σ z ((midCentre e t N θ ρ hr).root : Puiseux L K)) ^ N = 1 := by
  have hw := LocalEstimates.Facet.wild_coprime hN
  have hb := (middle_bill (e := e) hr hρ hθ hw (hg t)).1
  have ha : Absolute σ z ((midCentre e t N θ ρ hr).root : Puiseux L K) :=
    absoluteM_of_lt hb.quote hz () ()
  rw [← map_pow, eval_midCentre_pow e t hr hρ ha ht, map_one]

/-- The marked sheet supplied to the two terminal routes. -/
def middle :
    {u : ℂˣ // u ^ N = 1 ∧
      τ (eval σ z ((midCentre e t N θ ρ hr).root : Puiseux L K)) = u} := by
  have h := mid_power σ z τ hr hρ hN hθ ht hg hz
  generalize τ (eval σ z ((midCentre e t N θ ρ hr).root : Puiseux L K)) = w at h ⊢
  have hn : w ≠ 0 := fun he => zero_ne_one ((zero_pow (NeZero.ne N)).symm.trans (he ▸ h))
  exact ⟨Units.mk0 w hn, Units.ext h, rfl⟩

end
end SectionConjecture.LogBound.ReceiverRamp
