import SectionConjecture.LogBound.PlaneAnchor.ExactBlock
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The single square matrix of plane numerators

Index the rows by reduced monomials of degree at most N+d−2. Index the
columns by nonconstant reduced primitives of degree at most N, the d−1
correction terms and the chosen projective numerators. At any complex
fibre, the determinant tests independence of the reduced numerators.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor.Adjoint

variable {d N : ℕ} {n : Type} [Fintype n]

/-- One index set for all three kinds of columns. -/
abbrev ColumnIndex (d N : ℕ) (n : Type) := AuxIndex d N ⊕ n

/-- The expected size of the projective block gives a square matrix. -/
theorem square_size (hd : 2 ≤ d) (hn : d ≤ N)
    (hcard : Fintype.card n = (d - 1) * (d - 2)) :
    Nonempty (ColumnIndex d N n ≃ Terms d (N + d - 2)) := by
  apply Fintype.card_eq.mp
  rw [card_terms d N hd hn]
  simp only [ColumnIndex, AuxIndex, Fintype.card_sum, Fintype.card_fin, hcard]

section Coefficients

variable {R : Type} [CommRing R] (F : MvPolynomial (Fin 2) R)
    (ρ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R)
    (A : n → MvPolynomial (Fin 2) R)

/-- The reduced polynomial in each column. -/
def reducedColumn (d N : ℕ) (i : ColumnIndex d N n) : MvPolynomial (Fin 2) R :=
  ρ (Sum.elim (auxColumn F d N) A i)

/-- Coefficient matrix for a fixed ordering of the monomial rows. -/
def planeMatrix (e : ColumnIndex d N n ≃ Terms d (N + d - 2)) :
    Matrix (ColumnIndex d N n) (ColumnIndex d N n) R :=
  Matrix.of fun i j => (reducedColumn F ρ A d N j).coeff (e i).val

end Coefficients

private abbrev Poly := MvPolynomial (Fin 2) ℂ

variable {F : Poly} {ρ : Poly →ₗ[ℂ] Poly} {A : n → Poly}

omit [Fintype n] in
/-- The columns have no entries outside the stated set of rows. -/
theorem Reduces.support (h : Reduces F d ρ) (hd : 2 ≤ d) (hn : 0 < N)
    (hf : F.totalDegree = d) (ha : ∀ i, (A i).totalDegree ≤ N + d - 2)
    (j : ColumnIndex d N n) {s : Fin 2 →₀ ℕ} (hs : s ∈ (reducedColumn F ρ A d N j).support) :
    s.degree ≤ N + d - 2 ∧ s 1 < d := by
  refine ⟨(le_totalDegree hs).trans ((h.bound _).trans ?_),
    (monomial_le_degreeOf 1 hs).trans_lt (h.small _)⟩
  rcases j with (i | i) | i
  · exact (top_jacobian hn (by omega : 0 < d)
      ((totalDegree_monomial_le i.val (1 : ℂ)).trans i.property.1.1) hf.le).1
  · exact (totalDegree_monomial_le (residueExp i) (1 : ℂ)).trans
      ((residueExp_degree i).le.trans (by omega))
  · exact ha i

/-- The coefficient determinant can be tested using the polynomials
themselves. This equivalence applies also to the central equation. -/
theorem Reduces.det_iff [DecidableEq n] (h : Reduces F d ρ)
    (hd : 2 ≤ d) (hn : 0 < N) (hf : F.totalDegree = d)
    (ha : ∀ i, (A i).totalDegree ≤ N + d - 2)
    (e : ColumnIndex d N n ≃ Terms d (N + d - 2)) :
    IsUnit (planeMatrix F ρ A e).det ↔ LinearIndependent ℂ (reducedColumn F ρ A d N) := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit,
    Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro H a ha' j
    apply H a _ j
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    have he := congrArg (fun P : Poly => P.coeff (e i).val) ha'
    simp only [MvPolynomial.coeff_sum, coeff_smul] at he
    exact he
  · intro H a ha' j
    apply H a _ j
    ext1 s
    by_cases hs : s.degree ≤ N + d - 2 ∧ s 1 < d
    · obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      have he := congrFun ha' i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at he
      change ∑ j, a j • (reducedColumn F ρ A d N j).coeff (e i).val = 0 at he
      rw [hi] at he
      simp only [MvPolynomial.coeff_sum, coeff_smul]
      exact he
    · simp only [MvPolynomial.coeff_sum, coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [notMem_support_iff.mp (fun hm => hs (h.support hd hn hf ha i hm)), smul_zero]

end SectionConjecture.LogBound.PlaneTest
