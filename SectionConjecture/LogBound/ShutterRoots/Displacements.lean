import SectionConjecture.LogBound.ShutterRoots.Endpoint
import SectionConjecture.LogBound.ScalarGates.MixedEval

/-!
# Stationary marks during the ordinary step

Proof-OrdinaryRun §3 and Proof-ScalarJunction. Both calculations
use the same marked roots on the displaced point coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials
open scoped Classical
open Groups TorusActions
open ShutterMonomials

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (a : Marking N D g β θ) (hβ : β ≠ 0) {V : FI}

open ScalarGates

variable {L : Type} (P : V.α → K) (f : V.α → Puiseux L K)

/-- Mark the constant roots at the ordinary centre. A variable ramp
replaces the entry at 2 and a variable time replaces the entry at 0
in the arc calculation. The common calculation retains constant time. -/
def coeff : output V → K :=
  Sum.elim (Sum.elim P (fun _ => a.X 0)) ![a.time, a.X 1, 1, a.X 2, a.X 1, a.X 3]

/-- Only the point coordinates have a displacement. -/
def perturb : output V → Puiseux L K :=
  Sum.elim (Sum.elim f (fun _ => 0)) (fun _ => 0)

variable [Fintype L] {Z : Type} [NormedField Z] (φ : K →+* Z) (z : L → Z) (τ : Z →+* ℂ)
  (Y : V.α → ℂˣ) (u t : ℂˣ)

omit [NeZero N] in
private theorem eval_const (N : ℕ) (c : K) :
    τ (φ c * eval φ z (radical N (0 : Puiseux L K) : Puiseux L K)) = τ (φ c) := by
  rw [radical_zero_val, eval_one, mul_one]

/-- The mixed endpoint condition on all the stationary coordinates
of the ramp follows from the evaluations of the moving points alone. -/
theorem match_perturbed
    (hY : ∀ i, τ (φ (P i) * eval φ z (radical N (f i) : Puiseux L K)) = Y i)
    (i : output V) (hu : i ≠ .inr 2) (ht : i ≠ .inr 0) :
    τ (φ (a.coeff P i) * eval φ z (radical N (perturb (V := V) f i) : Puiseux L K)) =
      (a.endpoint hβ (τ.comp φ) Y u t).r i := by
  rcases i with (i | i) | i
  · exact hY i
  · exact eval_const φ z τ N (a.X 0)
  · fin_cases i
    · exact (ht rfl).elim
    · exact eval_const φ z τ N (a.X 1)
    · exact (hu rfl).elim
    · exact eval_const φ z τ N (a.X 2)
    · exact eval_const φ z τ N (a.X 1)
    · exact eval_const φ z τ N (a.X 3)

/-- With constant time the same computation works on every letter
other than the ramp coordinate. -/
theorem match_common (ht : τ (φ a.time) = t)
    (hY : ∀ i, τ (φ (P i) * eval φ z (radical N (f i) : Puiseux L K)) = Y i)
    (i : output V) (hu : i ≠ .inr 2) :
    τ (φ (a.coeff P i) * eval φ z (radical N (perturb (V := V) f i) : Puiseux L K)) =
      (a.endpoint hβ (τ.comp φ) Y u t).r i := by
  by_cases h : i = .inr 0
  · subst i
    exact (eval_const φ z τ N a.time).trans ht
  · exact a.match_perturbed hβ P f φ z τ Y u t hY i hu h

end
end SectionConjecture.LogBound.ShutterRoots.Marking
