import SectionConjecture.LogBound.ShortTranslations.Terms

/-!
# Spanning the degree cutoff with no denominators

Lemma 20.2 (`lem:nominated`), using the polynomial basis of Theorem 17.4.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]

/-- Every ordinary monomial has a falling factorial expression
at the same total degree cutoff, with coefficients in the ring. -/
theorem monomial_mem (m : Fin h →₀ ℕ) (hm : (m.sum fun _ e => e) ≤ d) :
    monomial m (1 : R) ∈ span R h d := by
  induction m using Finsupp.induction₂ generalizing d with
  | zero =>
    apply Submodule.subset_span
    exact ⟨origin h d, by simp [term, origin]⟩
  | add_single i b m _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)] at hm
    rw [monomial_add_single]
    clear * - hm ih
    induction b generalizing d with
    | zero =>
      rw [pow_zero, mul_one]
      exact ih hm
    | succ b hb =>
      cases d with
      | zero => omega
      | succ d =>
        rw [pow_succ, ← mul_assoc]
        exact mul_var (hb (d := d) (by omega)) _

/-- The falling factorials span precisely the polynomials of
total degree at most d. -/
theorem span_eq (R : Type) [CommRing R] (h d : ℕ) :
    span R h d = restrictTotalDegree (Fin h) R d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro P ⟨μ, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).mpr (term_degree variable_degree μ)
  · rw [restrictTotalDegree, restrictSupport_eq_span]
    apply Submodule.span_le.mpr
    rintro P ⟨m, hm, rfl⟩
    exact monomial_mem m hm

/-- Ordinary and falling factorial indices have the same
degree condition, also for zero variables. -/
def indices (h d : ℕ) :
    Request h d ≃ {m : Fin h →₀ ℕ // (m.sum fun _ e => e) ≤ d} where
  toFun μ := ⟨Finsupp.equivFunOnFinite.symm μ.exp, by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using μ.bound⟩
  invFun m := ⟨m.val, by
    have hm := m.property
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hm
    exact hm⟩
  left_inv μ := Request.ext (by simp)
  right_inv m := Subtype.ext (by simp)

/-- Identify the two finite sets using the standard monomial
basis. This counts the coefficients and does not perform the
change of basis. -/
def cardinality (R : Type) [CommRing R] (h d : ℕ) :
    (Request h d → R) ≃ restrictTotalDegree (Fin h) R d := by
  let s : Set (Fin h →₀ ℕ) := {m | (m.sum fun _ e => e) ≤ d}
  letI : Finite s := Finite.of_equiv _ (indices h d)
  exact ((indices h d).arrowCongr (Equiv.refl R)).trans
    (basisRestrictSupport R s).equivFun.toEquiv.symm

end
end SectionConjecture.LogBound.ShortTranslations
