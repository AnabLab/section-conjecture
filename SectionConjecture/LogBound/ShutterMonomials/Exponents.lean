import SectionConjecture.LogBound.Coding.OutputTape
import SectionConjecture.LogBound.ArcGates.PositivePowers

/-!
# The time and ramp powers of an active monomial

Pocode 148–193 and Proof-UniversalPrices §3. Use the integer
exponents of the two powered axes. The resulting fractional
ramp degree is the original ramp degree divided by the root order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterMonomials

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel VolumeComparison Puiseux Arith
open Coding.OutputJets ArcGates ScalarGates
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod)

variable {V : FI}

variable {L : Type} [DecidableEq L] {u t : L} {j k : ℕ}

/-- In the two formal variables the monomial uses its ramp and time powers. -/
def axes (u t : L) (j k : ℕ) (a : output V →₀ ℕ) : L → ℤ :=
  Pi.single u ((j * a (.inr 2) : ℕ) : ℤ) + Pi.single t ((k * a (.inr 0) : ℕ) : ℤ)

theorem axes_nonneg (a : output V →₀ ℕ) : 0 ≤ axes u t j k a :=
  add_nonneg (Pi.single_nonneg.mpr (Int.natCast_nonneg _))
    (Pi.single_nonneg.mpr (Int.natCast_nonneg _))

theorem at_ramp (hut : u ≠ t) (a : output V →₀ ℕ) :
    axes u t j k a u = ↑(j * a (.inr 2) : ℕ) := by
  rw [axes, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hut, add_zero]

variable {N : ℕ} {e : L → ℕ+}

theorem degree_eq (hut : u ≠ t) (hj : N * j = (e u : ℕ)) (a : output V →₀ ℕ) :
    rampDeg e u (axes u t j k a) = (a (.inr 2) : ℝ) / N := by
  have hpos : 0 < N * j := hj.symm ▸ (e u).pos
  have hj' : j ≠ 0 := (Nat.pos_of_mul_pos_left hpos).ne'
  rw [rampDeg, at_ramp hut, ← hj, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, mul_comm (j : ℝ),
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hj')]

theorem degree_lower (hut : u ≠ t) (hj : N * j = (e u : ℕ)) {a : output V →₀ ℕ}
    (ha : 0 < a (.inr 2)) : 1 / (N : ℝ) ≤ rampDeg e u (axes u t j k a) := by
  rw [degree_eq hut hj]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity)

end
end SectionConjecture.LogBound.ShutterMonomials
