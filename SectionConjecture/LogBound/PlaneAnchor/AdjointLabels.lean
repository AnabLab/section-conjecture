import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.ColumnSquare

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open PlaneAnchor

/-- The low half has as many entries as degree d−3 ternary monomials. -/
theorem twice_card_adjoints (d : ℕ) (hd : 3 ≤ d) :
    2 * Fintype.card (PlaneEquation.Terms (d - 3)) = (d - 1) * (d - 2) := by
  let e : Sym (Fin 3) (d - 3) ≃ PlaneEquation.Terms (d - 3) :=
    Sym.equivNatSum _ _
  rw [← Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin,
    show 3 + (d - 3) - 1 = d - 1 by omega, ← Nat.choose_symm (by omega : d - 3 ≤ d - 1),
    show d - 1 - (d - 3) = 2 by omega, mul_comm, show d - 1 = (d - 2) + 1 by omega,
    ← Nat.add_one_mul_choose_eq (d - 2) 1, Nat.choose_one_right]

/-- Degree of the numerator and power of the ordinate after evaluation
at infinity, for exact columns, residues, and the two adjoint halves. -/
def adjointLabel (d : ℕ) :
    ColumnIndex d d (PlaneEquation.Terms (d - 3) ⊕ PlaneEquation.Terms (d - 3)) → ℕ × ℕ :=
  Sum.elim
    (Sum.elim (fun e => (e.1.degree + d - 2, e.1 1)) (fun i => (d - 2, i.val)))
    (Sum.elim (fun e => (e.1 2 + e.1 0, e.1 0))
      (fun e => (d + (e.1 0 + 1) - 2, (e.1 2 + 1) + (e.1 0 + 1))))

/-- The degree separates low adjoints and residues. At degree `d - 2 + b`, primitives
have ordinate exponent at most `b`, whereas high adjoints have larger exponent. -/
theorem adjointLabel_injective (d : ℕ) (hd : 3 ≤ d) :
    Function.Injective (adjointLabel d) := by
  have two (e : Adjoint.Primitives d d) :
      0 < e.val.degree ∧ e.val.degree = e.val 0 + e.val 1 :=
    ⟨Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp e.2.2), by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]⟩
  have three (e : PlaneEquation.Terms (d - 3)) :
      e.val 0 + e.val 1 + e.val 2 = d - 3 := by
    simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_three] using e.2
  rintro ((a | a) | (a | a)) ((b | b) | (b | b)) he
  all_goals
    first | have ha := two a | have ha := three a | have ha := a.isLt
    first | have hb := two b | have hb := three b | have hb := b.isLt
    simp only [adjointLabel, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at he
  -- Mixed pairs are impossible. For pairs in one family, recover the index.
  all_goals first
    | omega
    | exact congrArg Sum.inl (congrArg Sum.inr (Fin.ext (by omega)))
    | simp only [Sum.inl.injEq, Sum.inr.injEq]; apply Subtype.ext; ext i
      fin_cases i <;> simp <;> omega

/-- Every label uses a power strictly below the degree of the plane equation. -/
theorem adjointLabel_bound (d : ℕ) (hd : 3 ≤ d)
    (i : ColumnIndex d d (PlaneEquation.Terms (d - 3) ⊕ PlaneEquation.Terms (d - 3))) :
    (adjointLabel d i).2 < d := by
  rcases i with ((e | i) | (e | e))
  · exact e.2.1.2
  · exact lt_of_lt_of_le i.isLt (Nat.sub_le ..)
  · have h := e.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
    change e.1 0 < d
    omega
  · have h := e.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
    change e.1 2 + 1 + (e.1 0 + 1) < d
    omega

end SectionConjecture.LogBound.PlaneTest
