import SectionConjecture.LogBound.MarkedPivots.Embedding
import SectionConjecture.LogBound.MarkedPivots.Fields

/-!
# One ordinary test for the common centre

Section 17.3. Include the coordinates even when the list of
orders is empty. The joint field of the list is allowed to
vary with the point and the alternative.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open JetHeight PriceRows OAI.NumberTheory.Transcendence Arith
attribute [local instance] Minors.field Minors.number Minors.finite

variable {k σ τ : Type} [Field k] {R : ℕ}
  (z : σ → k) (p : τ → MvPolynomial σ k)

/-- The tuple includes the centre itself, as needed for the
conversion between ordinary and logarithmic coordinates, and
the complete list of Taylor matrices with their minors. -/
def values (R : ℕ) : σ ⊕ Index σ τ R → k :=
  Sum.elim z (catalog z p R)

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite τ]

attribute [local instance] index_finite

/-- Ordinary test of the whole tuple over one finite field
extension of the rationals. -/
def test (ι : k →+* qbar) (R : ℕ) : Minors := record ι (values z p R)

/-- Its total cost is bounded by a multiple of the joint bound
on each matrix and the tuple height. The multiplier depends
only on the index types and the order cutoff. -/
theorem cost (ι : k →+* qbar) {C : ℝ}
    (h : ∀ a : Fin R, 1 + affineHeight z +
        affineHeight (joint (matrix (a.val + 1) (algebraMap k k) z p)) ≤ C)
    (hz : affineHeight z ≤ C) :
    ∑ j, height ((test z p ι R).val j) ≤ (Nat.card (σ ⊕ Index σ τ R) : ℝ) * C := by
  apply total
  rintro (i | j)
  · exact (height_le_affineHeight (Set.finite_range z) i).trans hz
  · apply coordinate z p _ j
    intro a
    exact (le_add_of_nonneg_left (add_nonneg zero_le_one (affineHeight_nonneg z))).trans (h a)

/-- The readings needed at the common centre in §17.3. -/
structure Read (w : k →+* ℂ) (R : ℕ) (T : ℝ) : Prop where
  centre : ∀ i, |Real.log ‖w (z i)‖| < T
  logs : ∀ j, |Real.log ‖w (catalog z p R j)‖| < T

/-- Both comparisons use the same embedding. -/
theorem success (ι : k →+* qbar) (w : qbar →+* ℂ) {T : ℝ}
    (h : ∀ j, |Real.log ‖w ((test z p ι R).ι ((test z p ι R).val j))‖| < T) :
    Read z p (w.comp ι) R T := by
  have hx := tested ι (values z p R) w h
  exact ⟨fun i => hx (.inl i), fun j => hx (.inr j)⟩

end
end SectionConjecture.LogBound.MarkedPivots
