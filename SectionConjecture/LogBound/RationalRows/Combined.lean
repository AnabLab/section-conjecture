import SectionConjecture.LogBound.RationalRows.Matrices
import SectionConjecture.LogBound.RationalRows.Tuple

/-!
# Joint height on the extended space

Lemma 12.2 (`lem:equations`). The new matrix can be estimated
using the original centre, at all orders and every division level.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Module
open RationalJets Complexity Equations.Jet

variable {k σ τ κ : Type} [Field k] [CharZero k] {P : Data k σ τ}
  {S : Set k} {w : σ → ℕ}

open JetHeight OAI.NumberTheory.Transcendence.Arith

variable {e : ℕ} {f : ℕ → κ → MvPolynomial (σ ⊕ τ) k}
  {v : σ ⊕ τ → ℕ} [Finite σ] [Finite τ] [Finite κ]

/-- Account for both the centre and the entire matrix. The overhead
depends on the fixed graph and cutoff but the exponent e does not. -/
theorem Bound.estimate (B : Bound v e f) (P : Data k σ τ) (R : ℕ)
    (L : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra k L] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (r i : ℕ) (x : σ → L) (y : τ → L), P.Defined x → P.Solves x y →
        1 + affineHeight (Sum.elim x y) + affineHeight
          (joint (matrix i (algebraMap k L) (Sum.elim x y) (B.rows r R))) ≤
            C * ((2 : ℝ) ^ r) ^ e * (1 + affineHeight x) := by
  obtain ⟨U, hu, tu⟩ := height_tuple P L
  obtain ⟨V, hv, tv⟩ := B.jet_height R
  refine ⟨(1 + V) * U, one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hv) hu, ?_⟩
  intro r i x y hx hy
  let D := ((2 : ℝ) ^ r) ^ e
  have hd : 1 ≤ D := one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hz := le_mul_of_one_le_left (add_nonneg zero_le_one
    (affineHeight_nonneg (Sum.elim x y))) hd
  refine (add_le_add hz (tv r i (Sum.elim x y))).trans ?_
  have h := mul_le_mul_of_nonneg_left (tu x y hx hy)
    (show 0 ≤ (1 + V) * D by positivity)
  unfold D at *
  linarith only [h]

end
end SectionConjecture.LogBound.RationalRows
