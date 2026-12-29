import SectionConjecture.LogBound.ShutterRoots.Evaluation

/-!
# Comparing the two specializations of the ramp

Proof-OrdinaryRun §§1 and 7. The slots can be different. The
positive slot powers recover the original marked values.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverRamp

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open Coding.SmallColumns.Table

/-- The selected values of the two ramp slots in one calculation.
The mesh orders refer to the original coordinates. -/
structure Ramp (L : Type) (p : Nat.Primes) (N : ℕ) where
  z : L → completedAt (some p)
  e : L → ℕ+
  g : L → ℝ
  u₀ : L
  u : L
  j : ℕ
  hj₀ : N * j = (e u₀ : ℕ)
  hj : N * j = (e u : ℕ)
  hu₀ : z u₀ ≠ 0
  hu : z u ≠ 0
  strict : ∀ i, ‖z i‖ < rad e g i

namespace Ramp

variable {L M : Type} {p : Nat.Primes} {N : ℕ} (a : Ramp L p N) (b : Ramp M p N)
  (τ : completedAt (some p) →+* ℂ)

theorem positive : 0 < (a.j : ℤ) := by
  have h : 0 < N * a.j := a.hj.symm ▸ (a.e a.u).pos
  exact_mod_cast Nat.pos_of_mul_pos_left h

/-- The marked left end of the ramp. -/
def deep : ℂˣ := slotRoot a.z τ a.u₀ a.hu₀ a.j

/-- The marked right end of the ramp. -/
def last : ℂˣ := slotRoot a.z τ a.u a.hu a.j

theorem deep_pow :
    ((a.deep τ ^ N : ℂˣ) : ℂ) = τ (a.z a.u₀ ^ (a.e a.u₀ : ℕ)) :=
  slotRoot_pow (e := fun o => o.elim 1 a.e) a.z τ a.hu₀ a.hj₀

theorem last_pow :
    ((a.last τ ^ N : ℂˣ) : ℂ) = τ (a.z a.u ^ (a.e a.u : ℕ)) :=
  slotRoot_pow (e := fun o => o.elim 1 a.e) a.z τ a.hu a.hj

/-- Specialize both calculations to the same values at both ends. -/
structure Matches : Prop where
  deep : a.z a.u₀ ^ (a.e a.u₀ : ℕ) = b.z b.u₀ ^ (b.e b.u₀ : ℕ)
  last : a.z a.u ^ (a.e a.u : ℕ) = b.z b.u ^ (b.e b.u : ℕ)

theorem deep_eq (h : a.Matches b) : a.deep τ ^ N = b.deep τ ^ N := by
  apply Units.ext
  rw [deep_pow, deep_pow, h.deep]

theorem last_eq (h : a.Matches b) : a.last τ ^ N = b.last τ ^ N := by
  apply Units.ext
  rw [last_pow, last_pow, h.last]

end Ramp

end
end SectionConjecture.LogBound.ReceiverRamp
