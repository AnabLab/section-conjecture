import SectionConjecture.LogBound.ShutterMonomials.Slots
import SectionConjecture.LogBound.ShutterMonomials.Exponents

/-!
# The based Puiseux monomial of a shutter atom

Pocode 148–193. Use the time and ramp powers of the two axes
and the four stationary entries of the actual tape.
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

/-- The shutter exponent itself is read separately, by the arc pair. -/
def series (u t : L) (j k : ℕ) (a : output V →₀ ℕ) : Puiseux L K :=
  arcMon (axes u t j k a) x (fun i => powers a i)

theorem based (hut : u ≠ t) (hj : N * j = (e u : ℕ)) {a : output V →₀ ℕ}
    (ha : 0 < a (.inr 2)) : Based (series x u t j k a) := by
  have hpos : 0 < N * j := hj.symm ▸ (e u).pos
  have hN := Nat.pos_of_mul_pos_right hpos
  exact based_arcMon_of_rampDeg (axes_nonneg a) (by positivity : 0 < 1 / (N : ℝ))
    (degree_lower hut hj ha) x _

variable [Fintype L] {W : Type} [NormedField W]

private theorem mon_power (z : L → W) (u : L) (j r : ℕ) :
    mon z (Pi.single u ((j * r : ℕ) : ℤ)) = (z u ^ j) ^ r := by
  rw [mon, Finset.prod_eq_single u]
  · rw [Pi.single_eq_same, zpow_natCast, pow_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ u) h

theorem eval_series (σ : K →+* W) (z : L → W) (a : output V →₀ ℕ) :
    eval σ z (series x u t j k a) =
      (∏ i, σ (x i) ^ powers a i) * (z u ^ j) ^ a (.inr 2) * (z t ^ k) ^ a (.inr 0) := by
  have h (l : L) (d : ℕ) : 0 ≤ (Pi.single l (d : ℤ) : L → ℤ) :=
    Pi.single_nonneg.mpr (Int.natCast_nonneg _)
  rw [series, arcMon, eval_single, axes, mon_add (fun i _ => h _ _ i) (fun i _ => h _ _ i),
    mon_power, mon_power, ← mul_assoc]
  simp only [zpow_natCast, map_prod, map_pow]

/-- The gate evaluation at the designated port is exactly the active
atom evaluated with the shutter letter removed. -/
theorem matches_eval (σ : K →+* W) (z : L → W) (ι : W →+* ℂ)
    (y : output V → ℂ) (a : output V →₀ ℕ) (ha : ∀ i, a (.inl (.inl i)) = 0)
    (hx : ∀ i, ι (σ (x i)) = y (fixed V i))
    (hu : ι (z u ^ j) = y (.inr 2)) (ht : ι (z t ^ k) = y (.inr 0)) :
    ι (eval σ z (series x u t j k a)) = monoEval a (Function.update y (.inr 4) 1) := by
  rw [eval_series, split a ha]
  simp only [map_mul, map_prod, map_pow, hx, ← hu, ← ht]

end
end SectionConjecture.LogBound.ShutterMonomials
