import SectionConjecture.LogBound.ShutterRoots.Displacements

/-!
# Principal branches for the ordinary ramp

Proof-OrdinaryRun §6.2. Only the point entries contribute to
the complex logarithm in the perturbed roots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials Groups TorusActions
open scoped Classical

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (a : Marking N D g β θ) (hβ : β ≠ 0) {V : FI}
  {L : Type} [Fintype L] (P : V.α → K) (f : V.α → Puiseux L K)
  (σ : K →+* completedAt none) (z : L → completedAt none)
  (Y : V.α → ℂˣ) (u t : ℂˣ)

omit [CharZero K] in
private theorem exp_const (N : ℕ) (c : K) :
    σ c * Complex.exp (Complex.log (1 + eval σ z (0 : Puiseux L K)) / N) = σ c := by
  rw [eval_zero, add_zero, Complex.log_one, zero_div, Complex.exp_zero, mul_one]

/-- Principal roots at infinity on every stationary letter. At
constant time supply the equation for its root. When the time letter
is omitted there is no further condition. -/
theorem match_exp
    (hY : ∀ i, σ (P i) * Complex.exp (Complex.log (1 + eval σ z (f i)) / N) = Y i)
    (i : output V) (hu : i ≠ .inr 2) (ht : i = .inr 0 → σ a.time = t) :
    σ (a.coeff P i) * Complex.exp (Complex.log (1 + eval σ z (perturb (V := V) f i)) / N) =
      (a.endpoint hβ σ Y u t).r i := by
  rcases i with (i | i) | i
  · exact hY i
  · exact exp_const σ z N (a.X 0)
  · fin_cases i
    · exact (exp_const σ z N a.time).trans (ht rfl)
    · exact exp_const σ z N (a.X 1)
    · exact (hu rfl).elim
    · exact exp_const σ z N (a.X 2)
    · exact exp_const σ z N (a.X 1)
    · exact exp_const σ z N (a.X 3)

/-- An archimedean slot with its chosen positive integral power. -/
def archSlot (z : L → completedAt none) (l : L) (hz : z l ≠ 0) (j : ℕ) : ℂˣ :=
  Units.mk0 _ (pow_ne_zero j hz)

end
end SectionConjecture.LogBound.ShutterRoots.Marking
