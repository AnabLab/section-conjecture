import SectionConjecture.LogBound.LocalTaylor.Data
import OAI.NumberTheory.Transcendence.Schanuel.Window.Translation

/-!
# Reversing the normalized coordinate change

Equation `eq:energy-reexpand` of [S], as used in Lemma 21.5
(`lem:fixD`). This change is applied to the polynomial jet of
the product with the inverse frame, before multiplying by the
outgoing frame.
-/

open Matrix

namespace SectionConjecture.LogBound.LocalTaylor

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel

/-- Lemma 21.5 (`lem:fixD`) and [S], lines 9247–9261.
The normalized change from a to b is `Window.jetMatrix n n (b-a)`
with row i scaled by b^i and column j by a^(−j). When i > j the
entry is zero. Thus `Window.jetMatrix_inv` for the unnormalized
translation suffices after cancellation of the diagonal factors. -/
theorem reexpand_inverse (n : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    reexpand n a b * reexpand n b a = 1 := by
  let D (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ z ^ i.val
  have hfactor (x y : ℂ) :
      reexpand n x y = D y * Window.jetMatrix n n (y - x) * D x⁻¹ := by
    ext i j
    dsimp only [D]
    rw [mul_diagonal, diagonal_mul]
    simp only [reexpand, Window.jetMatrix, of_apply]
    by_cases hij : i.val ≤ j.val
    · have hpow : x ^ (j.val - i.val) * x ^ i.val = x ^ j.val := by
        rw [← pow_add, Nat.sub_add_cancel hij]
      rw [div_pow, div_pow, inv_pow, ← hpow]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hij)]
  have hcancel (x : ℂ) (hx : x ≠ 0) : D x⁻¹ * D x = 1 := by
    simp [D, diagonal_mul_diagonal, inv_pow, hx]
  calc
    _ = D b * (Window.jetMatrix n n (b - a) *
        ((D a⁻¹ * D a) * Window.jetMatrix n n (a - b))) * D b⁻¹ := by
      simp only [hfactor, mul_assoc]
    _ = D b * D b⁻¹ := by
      rw [hcancel a ha, one_mul, ← neg_sub b a, Window.jetMatrix_inv le_rfl, mul_one]
    _ = 1 := by simpa only [inv_inv] using hcancel b⁻¹ (inv_ne_zero hb)

end
end SectionConjecture.LogBound.LocalTaylor
