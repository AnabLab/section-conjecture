import SectionConjecture.LogBound.MovingGates.SeriesValue

/-!
# Cancellation of the fixed parameter scales

Trperiod 800–848. The digit target is divided by the product of
the chart scale and the extra prime power. In the interpolation
formula the second factor cancels, leaving the ordinary chart
evaluated at the coordinates divided by its own scale.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground.Expansion

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds

variable {J S F : Type} [Field F] {φ : F →+* qbar} [Fintype J]
  {w : S → ℕ} {a : ℕ} {A L : ℝ} (D : Expansion φ w J a A L)
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ}

theorem scaled_values (U : Rule φ v p b) (c m : ℕ) (y : J → Small φ v U.t b)
    (x : J → completedAt v.base) {z : S → completedAt v.base}
    (hy : ∀ i, (y i).val.val = x i / ↑(m * p.val ^ (c + 1) : ℕ))
    (h : D.Evaluates (v.cHom.comp φ) (fun i => x i / m) z) :
    U.Values w c D.chart y z := by
  refine D.values U c y ?_
  have he : (fun i => (p.val : completedAt v.base) ^ (c + 1) * (y i).val.val) =
      fun i => x i / m := by
    funext i
    rw [hy, Nat.cast_mul, Nat.cast_pow, ← div_div, mul_div_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  rwa [he]

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground.Expansion
