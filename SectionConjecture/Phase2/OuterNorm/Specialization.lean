import SectionConjecture.Phase2.OuterNorm.AtNodes
import SectionConjecture.Phase2.OuterNorm.CoefficientVector

/-!
# Coordinates and specialization of the norm system

The polynomial variables are represented by their bounded coefficient
vectors, padded by zeros as necessary. All the expressions used as equations
commute with arbitrary changes of coefficient ring.
-/

noncomputable section

namespace SectionConjecture.Phase2.OuterNorm.Unknowns

open Polynomial

variable {A R : Type*} [CommRing A] [CommRing R] {n d : ℕ}

/-- Interpret a tuple as five polynomials of bounded degree. -/
def decode (x : Var n d → A) : Unknowns A where
  P₁ := ofCoeffs fun i ↦ x (.inl i)
  B := ofCoeffs fun i ↦ x (.inr (.inl i))
  H₁ := ofCoeffs fun i ↦ x (.inr (.inr (.inl i)))
  e := ofCoeffs (n := 1) fun i ↦ x (.inr (.inr (.inr (.inl i))))
  c := ofCoeffs (n := 1) fun i ↦ x (.inr (.inr (.inr (.inr i))))

/-- The five bounds are automatic for a tuple. -/
theorem bounded_decode (x : Var n d → A) : (decode x).Bounded n d :=
  ⟨natDegree_ofCoeffs_le _, natDegree_ofCoeffs_le _, natDegree_ofCoeffs_le _,
    natDegree_ofCoeffs_le _, natDegree_ofCoeffs_le _⟩

/-- Coefficient vector of the five polynomials. -/
def coords (f : Unknowns A) (n d : ℕ) : Var n d → A :=
  Sum.elim (fun i ↦ f.P₁.coeff i.val)
    (Sum.elim (fun i ↦ f.B.coeff i.val)
      (Sum.elim (fun i ↦ f.H₁.coeff i.val)
        (Sum.elim (fun i ↦ f.e.coeff i.val) (fun i ↦ f.c.coeff i.val))))

/-- Decoding after taking coefficients loses no terms within the degree bounds. -/
theorem Bounded.decode_coords {f : Unknowns A} (h : f.Bounded n d) :
    decode (f.coords n d) = f := by
  simp only [decode, coords, Sum.elim_inl, Sum.elim_inr, ofCoeffs_coeff h.degP,
    ofCoeffs_coeff h.degB, ofCoeffs_coeff h.degH, ofCoeffs_coeff h.degE, ofCoeffs_coeff h.degC]

/-- Every coordinate can be read off from the decoded tuple. -/
theorem coords_decode (x : Var n d → A) : (decode x).coords n d = x := by
  funext i
  rcases i with i | i | i | i | i <;> simp [decode, coords]

variable (φ : A →+* R) (f : Unknowns A) (q : ℕ) (u : A) (J D : A[X])

/-- Apply a change of coefficient ring to all five polynomials. -/
def map : Unknowns R :=
  ⟨f.P₁.map φ, f.B.map φ, f.H₁.map φ, f.e.map φ, f.c.map φ⟩

/-- Specialization acts coordinatewise. -/
theorem map_decode (x : Var n d → A) : (decode x).map φ = decode (φ ∘ x) := by
  simp only [decode, map, map_ofCoeffs, Function.comp_def]

/-- The undivided norm equation is compatible with specialization. -/
theorem map_normEq :
    (f.normEq q u J D).map φ = (f.map φ).normEq q (φ u) (J.map φ) (D.map φ) := by
  simp [map, normEq, U, P, H]

/-- Both divided value equations are compatible with specialization. -/
theorem map_valueEq : (f.valueEq q u).map φ = (f.map φ).valueEq q (φ u) := by
  simp [map, valueEq]

/-- Both divided derivative equations are compatible with specialization. -/
theorem map_slopeEq :
    (f.slopeEq q u J D).map φ = (f.map φ).slopeEq q (φ u) (J.map φ) (D.map φ) := by
  simp only [map, slopeEq, U, P, H, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one, Polynomial.map_pow,
    ← derivative_map, map_natCast, Polynomial.map_natCast, map_pow]

end SectionConjecture.Phase2.OuterNorm.Unknowns
