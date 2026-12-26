import SectionConjecture.LogBound.ScalarGates.PureMid
import SectionConjecture.LogBound.ScalarGates.PureVarEval

/-!
# Moving to a displaced marked root

Proof-OrdinaryRun §§1, 9. The relative displacement is a
based series. Use its actual radical in the initial step and
later as the stationary entry of the shared ramp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open ArcGates ScalarGates TorusActions TorusCovariance
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {x : K} (hx : x ≠ 0) (f : Puiseux L K)

/-- The marked root of the displaced value, before moving the ramp. -/
def centre (N : ℕ) {x : K} (hx : x ≠ 0) (f : Puiseux L K) : ArcCentre L K where
  root := ArcGates.constUnit x hx * radical N f
  aground := by
    rw [Units.val_mul]
    exact (aground_constUnit x hx).mul (by simpa using radical_aground N f 1)
  aground_inv := by
    rw [mul_inv, Units.val_mul]
    exact (aground_constUnit_inv x hx).mul (by simpa using radical_aground N f (-1))

omit [NeZero N] in
theorem centre_val :
    ((centre N hx f).root : Puiseux L K) = HahnSeries.C x * (radical N f : Puiseux L K) :=
  rfl

theorem centre_pow (hf : Based f) :
    ((centre N hx f).root : Puiseux L K) ^ N = HahnSeries.C (x ^ N) * (1 + f) := by
  rw [centre_val, mul_pow, map_pow, radical_pow hf]

variable {e : L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}
  {z : L → completedAt v}

theorem centre_bill (hf : Based f) (H : Bill e v σ h 0 (-10 * wild v N) f) :
    Bill e v σ h 0 (log ‖σ x‖ + infinity v / N) ((centre N hx f).root : Puiseux L K) ∧
    Bill e v σ h 0 (log ‖σ x⁻¹‖ + infinity v / N)
      (↑(centre N hx f).root⁻¹ : Puiseux L K) := by
  obtain ⟨h₁, h₂⟩ := bill_constUnit (e' := e) (h' := h) (σ := σ) x hx
  constructor
  · simp only [centre, Units.val_mul]
    simpa using h₁.mul (H.radical hf)
  · simp only [centre, mul_inv, Units.val_mul]
    simpa using h₂.mul (H.radical_inv hf)

theorem centre_absolute (hf : Based f) (H : Bill e v σ h 0 (-10 * wild v N) f)
    (hz : ∀ j, ‖z j‖ < rad e h j) :
    Absolute σ z ((centre N hx f).root : Puiseux L K) ∧
      Absolute σ z (↑(centre N hx f).root⁻¹ : Puiseux L K) :=
  ⟨absoluteM_of_lt (centre_bill hx f hf H).1.quote hz () (),
    absoluteM_of_lt (centre_bill hx f hf H).2.quote hz () ()⟩

theorem centre_eval (hf : Based f) (H : Bill e v σ h 0 (-10 * wild v N) f)
    (hz : ∀ j, ‖z j‖ < rad e h j) :
    eval σ z ((centre N hx f).root : Puiseux L K) =
      σ x * eval σ z (radical N f : Puiseux L K) := by
  have hr : Absolute σ z (radical N f : Puiseux L K) :=
    absoluteM_of_lt (H.radical hf).quote hz () ()
  rw [centre_val, eval_mul (absolute_C _) hr, eval_C]

end
end SectionConjecture.LogBound.InitialMotions
