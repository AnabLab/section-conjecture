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
  sorry

end
end SectionConjecture.LogBound.LocalTaylor
