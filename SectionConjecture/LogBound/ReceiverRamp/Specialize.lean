import SectionConjecture.LogBound.ShutterRoots.Evaluation

/-!
# The unmarked values agree at the receiver

Proof-OrdinaryRun §§1 and 7. The clock and both fixed letters
at value two are shared across the join.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters Groups
open Coding.OutputJets Coding.SmallColumns.Table ShutterMonomials

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (U : Marking N D g β θ) (hβ : β ≠ 0) {V : FI}

/-- Equality of the point, ramp and time values at a shared
embedding implies equality of the entire unmarked tuples. -/
theorem same_values (ψ : K →+* ℂ) {Y Y' : V.α → ℂˣ} {u u' t t' : ℂˣ}
    (hY : ∀ i, Y i ^ N = Y' i ^ N) (hu : u ^ N = u' ^ N) (ht : t ^ N = t' ^ N) :
    U.values hβ ψ Y u t = U.values hβ ψ Y' u' t' := by
  funext i
  rcases i with (i | i) | i
  · exact hY i
  · rfl
  · fin_cases i
    · exact ht
    · rfl
    · exact hu
    · rfl
    · rfl
    · rfl

variable {p : Nat.Primes} (σ : K →+* completedAt (some p)) (τ : completedAt (some p) →+* ℂ)
  {L : Type} {z : L → completedAt (some p)} {e : L → ℕ+} {a : L} {m : ℕ}

omit [CharZero K] [NeZero N] in
/-- The variable time on the arc specializes to the constant time
of the common run. The roots themselves may be different. -/
theorem same_time {t : ℂˣ} (ht : τ (σ U.time) = t)
    (ha : z a ≠ 0) (hm : N * m = (e a : ℕ)) (hθ : z a ^ (e a : ℕ) = σ θ) :
    t ^ N = slotRoot z τ a ha m ^ N := by
  apply Units.ext
  rw [slotRoot_pow (e := fun o => o.elim 1 e) z τ ha hm, Units.val_pow_eq_pow_val,
    ← ht, ← map_pow, ← map_pow, U.clock]
  exact congrArg τ hθ.symm

end
end SectionConjecture.LogBound.ShutterRoots.Marking
