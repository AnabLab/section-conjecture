import SectionConjecture.LogBound.ShutterMonomials.Monomial

/-!
# Price by the original ramp degree

Proof-UniversalPrices §3. Multiplying each stationary-to-ramp
ratio by the root order converts it to a rate per fractional
degree. Use positive exponents, including on the factorial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterMonomials

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel VolumeComparison Puiseux Arith
open Coding.OutputJets ArcGates ScalarGates
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod)

variable {V : FI}
variable {K L : Type} [Field K] [DecidableEq L]
    (x : Fin 4 → K) {u t : L} {j k : ℕ} {N : ℕ} {e : L → ℕ+}

/-- Convert a bound in units of ramp letters to the units of
the Puiseux degree. This also applies to the shutter degree. -/
theorem cost_ratio (hut : u ≠ t) (hj : N * j = (e u : ℕ))
    (a : output V →₀ ℕ) {m r : ℝ}
    (hm : m ≤ (a (.inr 2) : ℝ) * r) :
    m ≤ rampDeg e u (axes u t j k a) * ((N : ℝ) * r) := by
  have hpos : 0 < N * j := hj.symm ▸ (e u).pos
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right hpos).ne'
  rw [degree_eq hut hj, ← mul_assoc, div_mul_cancel₀ _ hN]
  exact hm

/-- Per-degree rates of the four stationary powers. -/
def prices (N : ℕ) (r : output V → ℝ) (i : Fin 4) : ℝ := N * r (fixed V i)

theorem prices_nonneg {r : output V → ℝ} (hr : 0 ≤ r) : 0 ≤ prices N r :=
  fun i => mul_nonneg (Nat.cast_nonneg _) (hr (fixed V i))

variable [Fintype L] {v : Option Nat.Primes} (σ : K →+* completedAt v)
    {r : output V → ℝ} {h : L → ℝ}

/-- Charge only the positive logarithms of the stationary entries. -/
theorem bill (hut : u ≠ t) (hj : N * j = (e u : ℕ)) (a : output V →₀ ℕ)
    (hr : ∀ c, (a c : ℝ) ≤ (a (.inr 2) : ℝ) * r c) (hh : 0 ≤ h) :
    Bill e v σ h 0 (rampDeg e u (axes u t j k a) *
      (positiveEnvelope (prices N r) x σ - h u)) (series x u t j k a) :=
  bill_arcMon_nat x σ e hh (axes_nonneg a) u (b := powers a)
    (fun i => cost_ratio hut hj a (hr (fixed V i)))

/-- The finite-place coefficient bound when all four letters are integral. -/
theorem bill_integral (hut : u ≠ t) (hj : N * j = (e u : ℕ)) (a : output V →₀ ℕ)
    (hr : ∀ c, (a c : ℝ) ≤ (a (.inr 2) : ℝ) * r c) (hh : 0 ≤ h)
    (hx : ∀ i, ‖σ (x i)‖ ≤ 1) :
    Bill e v σ h 0 (rampDeg e u (axes u t j k a) * (0 - h u)) (series x u t j k a) := by
  have he := bill (k := k) x σ hut hj a hr hh
  rwa [positiveEnvelope_zero x σ _ hx] at he

end
end SectionConjecture.LogBound.ShutterMonomials
