import SectionConjecture.LogBound.MarkedPivots.Test
import SectionConjecture.LogBound.MarkedPivots.Scale

/-!
# Subexponential right inverses for all orders

Section 17.3 (`sec:ordinary6`). The linear map sends coefficients
to a linear combination of equation rows. The cutoff is imposed
by a single ordinary test.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open Filter JetHeight Scales
variable {k σ τ : Type} [Field k] {R : ℕ} {z : σ → k} {p : τ → MvPolynomial σ k}
  {w : k →+* ℂ} {T : ℝ}

/-- A bounded linear solution to the row equations, relative to
the sup norm. The input need only be in the span of the rows. -/
def RightInverse (A : Matrix τ σ ℂ) (M : ℝ) : Prop :=
  ∀ [Fintype σ] [Fintype τ], ∃ L : (σ → ℂ) →ₗ[ℂ] (τ → ℂ),
    (∀ y ∈ LinearMap.range A.transpose.mulVecLin, A.transpose.mulVecLin (L y) = y) ∧
    ∀ y, ‖L y‖ ≤ M * ‖y‖

/-- The norm cost for a single order after reading the list. -/
theorem Read.inverse (h : Read z p w R T)
    (a : Fin R) (J : Pivot (matrix (a.val + 1) (algebraMap k k) z p))
    {M : ℝ} (hm : Nat.card (Column σ (a.val + 1)) *
      (Nat.card τ : ℝ) ^ 2 * Real.exp (2 * T) ≤ M) :
    RightInverse (matrix (a.val + 1) w (w ∘ z) p) M := by
  intro _ _
  obtain ⟨L, hl, hb⟩ := BoundedLift.linear (from_catalog h.logs a J) (by positivity)
  refine ⟨L, hl, fun y => ?_⟩
  rw [mul_assoc (Nat.card (Column σ (a.val + 1)) : ℝ)] at hm
  exact (hb y).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

/-- One scale threshold, fixed before the point and the
coefficient list, suffices at all orders and on the whole
interval of loss exponents in §17.3. -/
theorem frames (σ τ : Type) (R : ℕ) (B : Band) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ d s, B.admits d s →
      ∀ (z : σ → k) (p : τ → MvPolynomial σ k) (w : k →+* ℂ),
        Read z p w R (x ^ (B.α + 10 * B.upper)) →
        ∀ (a : Fin R), Pivot (matrix (a.val + 1) (algebraMap k k) z p) →
          RightInverse (matrix (a.val + 1) w (w ∘ z) p) (Real.exp (ε * x ^ s)) := by
  let C (a : Fin R) := (Nat.card (Column σ (a.val + 1)) : ℝ) * (Nat.card τ : ℝ) ^ 2
  filter_upwards [eventually_all.mpr (fun a => negligible B (C a) hε)] with x hx
  intro d s hs z p w h a J
  exact h.inverse a J (hx a d s hs)

end
end SectionConjecture.LogBound.MarkedPivots
