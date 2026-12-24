import SectionConjecture.LogBound.RationalRows.Extra
import SectionConjecture.LogBound.Height.RootsOfUnity

/-!
# Height of the centre with rational coordinates

Lemma 12.2 (`lem:equations`). Heights of the original tuple
control the new coordinates without any factor depending on the
division level, also near the poles of the rational functions.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open MvPolynomial Module
open RationalJets Complexity Equations.Jet

variable {k σ τ κ : Type} [Field k] [CharZero k] {P : Data k σ τ}
  {S : Set k} {w : σ → ℕ}

open OAI.NumberTheory.Transcendence.Arith

variable [Finite σ] [Finite τ] (P : Data k σ τ)
  (L : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra k L]

omit [CharZero k] [Finite τ] in
/-- One constant per coordinate, uniform on its entire domain of
definition over the centre field. -/
theorem height_entry (j : τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : σ → L) (y : τ → L), P.Defined x → P.Solves x y →
      height (y j) ≤ C * (1 + affineHeight x) := by
  let := Fintype.ofFinite σ
  obtain ⟨A, B, ha, hb, h⟩ := RootsOfUnity.exists_height_aeval_le (K := L) (P.num j)
  obtain ⟨C, D, hc, hd, g⟩ := RootsOfUnity.exists_height_aeval_le (K := L) (P.den j)
  refine ⟨A + B + C + D, by positivity, ?_⟩
  intro x y hx hy
  have eq : y j = aeval x (P.num j) / aeval x (P.den j) :=
    (eq_div_iff (hx j).ne_zero).mpr ((mul_comm _ _).trans (hy j))
  rw [eq]
  refine (height_div_le _ _).trans ((add_le_add (h x) (g x)).trans ?_)
  nlinarith [affineHeight_nonneg x]

omit [CharZero k] in
/-- The simultaneous enlarged tuple, with no choice of a new
set of constants after specifying the point. -/
theorem height_tuple :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : σ → L) (y : τ → L), P.Defined x → P.Solves x y →
      1 + affineHeight (Sum.elim x y) ≤ C * (1 + affineHeight x) := by
  let := Fintype.ofFinite τ
  choose C hc h using height_entry P L
  refine ⟨1 + ∑ j, C j, le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hc j), ?_⟩
  intro x y hx hy
  refine (add_le_add le_rfl (affineHeight_sumElim_le (Set.finite_range x)
    (Set.finite_range y))).trans ?_
  rw [← add_assoc, add_mul, one_mul, Finset.sum_mul]
  exact add_le_add le_rfl ((affineHeight_le_sum y).trans
    (Finset.sum_le_sum (fun j _ => h j x y hx hy)))

end
end SectionConjecture.LogBound.RationalRows
