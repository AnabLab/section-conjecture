import SectionConjecture.LogBound.RationalRows.Clearing
import SectionConjecture.LogBound.JetHeight.Integral

/-!
# The extended matrices, their pivots and their heights

Lemma 12.2 (`lem:equations`). All orders and embeddings use the
same list. The height cost covers every minor, including the
one that works at all embeddings.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Module
open RationalJets Complexity Equations.Jet

variable {k σ τ κ : Type} [Field k] [CharZero k] {P : Data k σ τ}
  {S : Set k} {w : σ → ℕ}

namespace Bound

variable {e : ℕ} {f : ℕ → κ → MvPolynomial σ k} (B : Bound w e f)

open OAI.NumberTheory.Transcendence.Arith JetHeight

variable {L : Type} [Field L] [Algebra k L] {h r : ℕ} {x : σ → L}

/-- Vanishing at a solution is preserved over any extension. -/
theorem vanish (hx : Valid h x (f r)) (R : ℕ) (j) : aeval x (B.rows r R j) = 0 :=
  (B.ground.vanish_iff _).mpr (equations_vanish _ hx.vanish j)

variable [Finite σ] [Finite κ]

/-- At each order one pivot computes the ranks for all embeddings
of the point, even when the rank is zero. -/
theorem common [CharZero L] [Algebra.IsAlgebraic ℚ L] (hx : Valid h x (f r))
    (i R : ℕ) (hi : i + 1 ≤ R) :
    ∃ J : Pivot (matrix (i + 1) (algebraMap k L) x (B.rows r R)),
      Nat.card (Column σ (i + 1)) - J.index.1.val ≤ (i + 1) ^ (h - 1) ∧
      ∀ φ : L →+* ℂ, J.index.1.val = finrank ℂ (images (i + 1) φ x (B.rows r R)) := by
  have := labels_finite (σ := σ) (τ := κ) R
  obtain ⟨J, hj⟩ := pivot (i + 1) x (B.rows r R)
  refine ⟨J, ?_, hj⟩
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  have := JetHeight.finite (σ := σ) (i + 1)
  let := Fintype.ofFinite (Column σ (i + 1))
  rw [Nat.card_eq_fintype_card, ← dimension (k := ℂ) (σ := σ) (d := i + 1), hj φ,
    rows, B.ground.images]
  exact hx.rank φ i R hi

/-- No factor depending on the division level comes from the number
of columns. The estimate even holds away from the solution set. -/
theorem jet_height (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : Type} [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M] [Algebra k M]
        (r i : ℕ) (z : σ → M),
        affineHeight (joint (matrix i (algebraMap k M) z (B.rows r R))) ≤
          C * ((2 : ℝ) ^ r) ^ e * (1 + affineHeight z) := by
  have := labels_finite (σ := σ) (τ := κ) R
  let U := affineHeight (Subtype.val : pool B.ground → k)
  refine ⟨factor (Nat.card (Labels σ κ R)) U * (R + B.size : ℕ),
    mul_nonneg (factor_nonneg (Nat.cast_nonneg _) (affineHeight_nonneg _)) (Nat.cast_nonneg _),
    ?_⟩
  intro M _ _ _ _ r i z
  have he := cleared_bound B.ground B.finite (B.multiples r R) (B.positive r R)
    (algebraMap k M) z i
  simpa only [rows, order, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, U] using he

end Bound

end
end SectionConjecture.LogBound.RationalRows
