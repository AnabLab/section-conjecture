import SectionConjecture.LogBound.RationalRows.Clearing

/-!
# The field of the rows is independent of a later certificate

Proof-ArcField §2. Clear the row with the original certificate,
then divide by the nonzero rational factor. Clearing the same
row with another certificate leaves its field of definition
unchanged, even when the second certificate uses more constants.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Equations.Jet

variable {k S J F : Type} [Field k] [CharZero k] [Field F]
  {w : S → ℕ} {e : ℕ} {f : ℕ → J → MvPolynomial S k} {ι : F →+* k}

/-- Field condition on the monomial multiples before clearing. -/
def RowsOver (ι : F →+* k) (f : ℕ → J → MvPolynomial S k) : Prop :=
  ∀ (r R : ℕ) (j) (d : S →₀ ℕ), AddMonoidAlgebra.coeff (equations R (f r) j) d ∈ Set.range ι

theorem RowsOver.of_bound (b : Bound w e f) (h : (b.ground.field : Set k) ⊆ Set.range ι) :
    RowsOver ι f := by
  intro r R j d
  have hc := h (b.coefficients r R j d).1
  rw [Bound.rows, Function.comp_apply, b.ground.coeff] at hc
  have hn : (b.ground.den : k) ^ b.order r R ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr b.ground.pos.ne')
  have he : (b.ground.den : k) ^ b.order r R ∈ ι.fieldRange :=
    pow_mem (natCast_mem _ _) _
  have hq := ι.fieldRange.mul_mem (ι.fieldRange.inv_mem he) hc
  rwa [inv_mul_cancel_left₀ hn] at hq

/-- The denominator and the exponent may both change. -/
theorem RowsOver.coeff (h : RowsOver ι f) (b : Bound w e f) (r R : ℕ) (j) (d : S →₀ ℕ) :
    AddMonoidAlgebra.coeff (b.rows r R j) d ∈ Set.range ι := by
  rw [Bound.rows, Function.comp_apply, b.ground.coeff]
  exact ι.fieldRange.mul_mem (pow_mem (natCast_mem _ _) _) (h r R j d)

end
end SectionConjecture.LogBound.RationalRows
