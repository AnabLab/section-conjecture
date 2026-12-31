import SectionConjecture.Phase2.OuterNorm.Equations
import SectionConjecture.Phase2.OuterNorm.HighCoeffs

/-!
# Recovering the norm identity from the divided equations

The two value equations and two derivative equations replace the four
lowest coefficients. They suffice together with the other coefficients
even when the scalar u vanishes.
-/

namespace SectionConjecture.Phase2.OuterNorm.Unknowns

open Polynomial

variable {A : Type*} [CommRing A] {f : Unknowns A} {q n d : ℕ}

/-- Degree restrictions on the five blocks of variables. -/
structure Bounded (f : Unknowns A) (n d : ℕ) : Prop where
  degP : f.P₁.natDegree ≤ n
  degB : f.B.natDegree ≤ n - d
  degH : f.H₁.natDegree ≤ 2 * d
  degE : f.e.natDegree ≤ 1
  degC : f.c.natDegree ≤ 1

/-- The degree bound survives formation of the first factor. -/
theorem Bounded.degree_P (h : f.Bounded n d) (q : ℕ) (u : A) {J : A[X]}
    (hJ : J.natDegree ≤ 2) : (f.P q u J).natDegree ≤ n + 2 := by
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_mul_le_of_le hJ h.degP).trans (by omega)
  · exact ((natDegree_C_mul_le _ _).trans h.degE).trans (by omega)

/-- The degree bound on the second quotient, without the affine correction. -/
theorem Bounded.degree_quotient (h : f.Bounded n d) {D : A[X]} (hd : d ≤ n)
    (hD : D.natDegree ≤ d) : (f.P₁ + D * f.B).natDegree ≤ n :=
  natDegree_add_le_of_degree_le h.degP ((natDegree_mul_le_of_le hD h.degB).trans (by omega))

/-- The degree bound on the second factor, including the affine correction. -/
theorem Bounded.degree_U (h : f.Bounded n d) (q : ℕ) (u : A) {J D : A[X]} (hd : d ≤ n)
    (hJ : J.natDegree ≤ 2) (hD : D.natDegree ≤ d) : (f.U q u J D).natDegree ≤ n + 2 := by
  refine natDegree_add_le_of_degree_le (h.degree_P q u hJ) ?_
  exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hJ hD) h.degB).trans (by omega)

/-- The degree of the proposed root is at most twice the number of sample points. -/
theorem Bounded.degree_H (h : f.Bounded n d) (u : A) {J : A[X]}
    (hJ : J.natDegree ≤ 2) : (f.H u J).natDegree ≤ 2 * d + 2 := by
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_mul_le_of_le hJ h.degH).trans (by omega)
  · exact ((natDegree_C_mul_le _ _).trans h.degC).trans (by omega)

/-- Conditions on the norm difference and its divided values at a and b. -/
structure Vanishes (f : Unknowns A) (q n : ℕ) (u a b : A) (D : A[X]) : Prop where
  high : ∀ i : Fin (2 * n + 1),
    (f.normEq q u ((X - C a) * (X - C b)) D).coeff (i.val + 4) = 0
  value : ∀ s, s = a ∨ s = b → (f.valueEq q u).eval s = 0
  slope : ∀ s, s = a ∨ s = b → (f.slopeEq q u ((X - C a) * (X - C b)) D).eval s = 0

/-- The selected coefficients and four divided equations force the entire
norm identity. The proof is uniform in the characteristic. -/
theorem Vanishes.norm {k : Type*} [Field k] {f : Unknowns k} {a b u : k} {D : k[X]}
    (h : f.Vanishes q n u a b D) (hf : f.Bounded n d) (hq : 2 < q)
    (hn : n = q - 2 + q * d) (hab : a ≠ b) (hD : D.natDegree = d) :
    f.normEq q u ((X - C a) * (X - C b)) D = 0 := by
  let J := (X - C a) * (X - C b)
  have hJ : J.natDegree ≤ 2 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le a) (natDegree_X_sub_C_le b)
  have hd : d ≤ n := (Nat.le_mul_of_pos_left d (show 0 < q by omega)).trans (by omega)
  have hdeg : (f.normEq q u J D).natDegree ≤ 2 * n + 4 :=
    natDegree_outer_norm_equation hq hn a b u hD (hf.degree_P q u hJ)
      (hf.degree_U q u hd hJ hD.le) hf.degB (hf.degree_H u hJ)
  have hz (s : k) (hs : s = a ∨ s = b) : (f.normEq q u J D).eval s = 0 ∧
      (derivative (f.normEq q u J D)).eval s = 0 := by
    have hj : J.eval s = 0 := by rcases hs with rfl | rfl <;> simp [J]
    rw [eval_normEq _ _ _ _ _ hj hq.le, eval_derivative_normEq _ _ _ _ _ hj (by omega),
      h.value s hs, h.slope s hs, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  obtain ⟨ha, ha'⟩ := hz a (.inl rfl)
  obtain ⟨hb, hb'⟩ := hz b (.inr rfl)
  exact eq_zero_of_high_coeffs hab hdeg h.high ha ha' hb hb'

end SectionConjecture.Phase2.OuterNorm.Unknowns
