import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-! # Counting the filtered monomials and nonconstant primitives -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- Monomials of total degree at most `N` and ordinate degree less than `d`. -/
abbrev Terms (d N : ℕ) := {e : Fin 2 →₀ ℕ // e.degree ≤ N ∧ e 1 < d}

/-- The same monomials with the constant term removed. -/
abbrev Primitives (d N : ℕ) := {e : Fin 2 →₀ ℕ // (e.degree ≤ N ∧ e 1 < d) ∧ e ≠ 0}

instance fintypeTerms (d N : ℕ) : Fintype (Terms d N) :=
  Set.Finite.fintype ((Finsupp.finite_of_degree_le N).subset fun _ h => h.1)

instance fintypePrimitives (d N : ℕ) : Fintype (Primitives d N) :=
  Set.Finite.fintype ((Finsupp.finite_of_degree_le N).subset fun _ h => h.1.1)

private def termsByOrdinate (d N : ℕ) : Terms d N ≃ Σ j : Fin d, Fin (N + 1 - j.val) where
  toFun e := ⟨⟨e.1 1, e.2.2⟩, ⟨e.1 0, by
    have h := e.2.1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    change e.1 0 < N + 1 - e.1 1
    omega⟩⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm ![x.2.val, x.1.val], by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    change x.2.val + x.1.val ≤ N ∧ x.1.val < d
    have := x.2.isLt
    omega⟩
  left_inv e := by
    apply Subtype.ext
    ext j
    fin_cases j <;> rfl
  right_inv _ := rfl

private theorem card_terms_sum (d N : ℕ) :
    Fintype.card (Terms d N) = ∑ j : Fin d, (N + 1 - j.val) := by
  rw [Fintype.card_congr (termsByOrdinate d N), Fintype.card_sigma]
  simp only [Fintype.card_fin]

private theorem card_terms_origin (d N : ℕ) (hd : 0 < d) :
    Fintype.card (Terms d N) = Fintype.card (Primitives d N) + 1 := by
  let z : Terms d N := ⟨0, by simp [hd]⟩
  let e : {x : Terms d N // x ≠ z} ≃ Primitives d N :=
    (Equiv.subtypeEquivRight (q := fun x : Terms d N => x.val ≠ 0)
      (fun _ => not_congr Subtype.ext_iff)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun e : Fin 2 →₀ ℕ => e.degree ≤ N ∧ e 1 < d)
          (fun e => e ≠ 0))
  rw [← Fintype.card_congr (Equiv.optionSubtypeNe z), Fintype.card_option, Fintype.card_congr e]

/-- Each of the `d` ordinate exponents contributes `d - 2` new terms.
The constant term accounts for the remaining difference with the primitives. -/
theorem card_terms (d N : ℕ) (hd : 2 ≤ d) (hn : d ≤ N) :
    Fintype.card (Terms d (N + d - 2)) = Fintype.card (Primitives d N) + (d - 1) +
      ((d - 1) * (d - 2)) := by
  have grow : Fintype.card (Terms d (N + d - 2)) = Fintype.card (Terms d N) + d * (d - 2) := by
    rw [card_terms_sum, card_terms_sum]
    calc
      _ = ∑ j : Fin d, ((N + 1 - j.val) + (d - 2)) :=
        Finset.sum_congr rfl fun j _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have mul : (d - 1) * (d - 2) + (d - 2) = d * (d - 2) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [grow, card_terms_origin d N (by omega), ← mul]
  omega

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
