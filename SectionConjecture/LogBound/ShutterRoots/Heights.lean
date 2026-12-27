import SectionConjecture.LogBound.ShutterRoots.Endpoint

/-!
# Prices independent of the root choices

Proof-UniversalPrices §3. Cancel the order in the fractional
ramp prices against the height of each chosen radical.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials
open scoped Classical
open Groups

variable {K : Type} [Field K] [NumberField K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (a : Marking N D g β θ)

/-- The four values underlying the stationary marked roots. -/
def centres (D : ℕ) (g : EncodingParameters) (β : K) : Fin 4 → K :=
  ![β, 2, (D : K)⁻¹, g.H]

omit [NeZero N] [NumberField K] in
theorem powers (i : Fin 4) : a.X i ^ N = centres D g β i := by
  fin_cases i
  · exact a.roots.basis
  · exact a.roots.binary
  · exact eq_inv_of_mul_eq_one_right a.roots.denominator
  · exact a.roots.factorial

omit [NeZero N] in
/-- The order multiplying a stationary exponent cancels the
denominator in the height of its root. -/
theorem stationary_price {V : FI} (r : output V → ℝ) :
    ∑ i, prices N r i * (2 * height (a.X i)) =
      ∑ i, r (ShutterMonomials.fixed V i) * (2 * height (centres D g β i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← a.powers, height_pow, prices]
  ring

theorem middle_price :
    (N : ℝ) * (2 * height (a.X 1) + 2 * height a.ρ + 2 / N * 1) =
      2 * height (2 : K) + 2 * height (1 + θ) + 2 := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← a.roots.binary, ← a.mid, height_pow, height_pow]
  field_simp

end
end SectionConjecture.LogBound.ShutterRoots.Marking
