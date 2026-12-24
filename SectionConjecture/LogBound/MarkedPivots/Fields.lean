import SectionConjecture.LogBound.PriceRows.Ordinary

/-!
# Recording the chosen algebraic entries in one number field

For the ordinary estimate in §17.3 the field only has to
contain the list at one alternative. Use its joint field, so
the recorded complex embedding evaluates the actual entries.
-/

namespace SectionConjecture.LogBound.MarkedPivots

noncomputable section

open OAI.NumberTheory.Transcendence Arith PriceRows
attribute [local instance] Minors.field Minors.number Minors.finite

variable {k J : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite J]
  (ι : k →+* qbar) (x : J → k)

/-- Put all entries and pivots in their joint number field.
The embedding is the restriction of the one used by the sample. -/
def record : Minors where
  K := jointField x
  number := numberField_jointField (Set.finite_range x)
  ι := ι.comp (jointField x).val.toRingHom
  J := J
  finite := Fintype.ofFinite J
  val := jointRep x

/-- A height bound per coordinate charges one copy per index.
The field degree does not enter this estimate. -/
theorem total {C : ℝ} (h : ∀ j, height (x j) ≤ C) :
    ∑ a, height ((record ι x).val a) ≤ (Nat.card J : ℝ) * C := by
  let := Fintype.ofFinite J
  change ∑ a : J, height (jointRep x a) ≤ _
  calc
    _ ≤ ∑ _ : J, C := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← height_map (jointField x).val (jointRep x j)]
      exact h j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The logarithm tested in the arithmetic row is the logarithm
at the recorded complex embedding of the entire algebraic tuple. -/
theorem tested (w : qbar →+* ℂ) {T : ℝ}
    (h : ∀ a, |Real.log ‖w ((record ι x).ι ((record ι x).val a))‖| < T) :
    ∀ j, |Real.log ‖(w.comp ι) (x j)‖| < T :=
  fun j => h j

end
end SectionConjecture.LogBound.MarkedPivots
