import Mathlib.RingTheory.Polynomial.Resultant.Basic
import SectionConjecture.Phase2.OuterNorm.System

/-!
# The principal open for the special solution

The resultant with fixed degree bounds specializes under arbitrary ring
homomorphisms. Include both leading coefficients so that the specialized
resultant still computes coprimality with the same degree parameters.
-/

noncomputable section

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {A R : Type*} [CommRing A] [CommRing R] {n d : ℕ}

/-- The two degree tests, the two values picking the branches, and
coprimality of the two quotients. -/
def openValue (P U : A[X]) (n : ℕ) (a b : A) : A :=
  P.coeff n * U.coeff n * U.eval a * P.eval b * resultant P U n n

/-- One nonvanishing test for all hypotheses on the two quotients. -/
theorem openValue_ne_zero_iff {k : Type*} [Field k] {P U : k[X]} {a b : k}
    (hp : P.natDegree ≤ n) (hu : U.natDegree ≤ n) :
    openValue P U n a b ≠ 0 ↔ P.natDegree = n ∧ U.natDegree = n ∧
      U.eval a ≠ 0 ∧ P.eval b ≠ 0 ∧ IsCoprime P U := by
  simp only [openValue, ne_eq, mul_eq_zero, not_or]
  constructor
  · rintro ⟨⟨⟨⟨hp', hu'⟩, ha⟩, hb⟩, hr⟩
    have hP := hp.antisymm (le_natDegree_of_ne_zero hp')
    have hU := hu.antisymm (le_natDegree_of_ne_zero hu')
    refine ⟨hP, hU, ha, hb, ?_⟩
    have hP0 : P ≠ 0 := fun h ↦ hb (by rw [h, eval_zero])
    by_contra hc
    have he := resultant_eq_zero_iff.mpr (And.intro (Or.inl hP0) hc)
    rw [hP, hU] at he
    exact hr he
  · rintro ⟨hP, hU, ha, hb, hc⟩
    have hP0 : P ≠ 0 := fun h ↦ hb (by rw [h, eval_zero])
    have hU0 : U ≠ 0 := fun h ↦ ha (by rw [h, eval_zero])
    refine ⟨⟨⟨⟨?_, ?_⟩, ha⟩, hb⟩, ?_⟩
    · rwa [← hP, coeff_natDegree, leadingCoeff_eq_zero]
    · rwa [← hU, coeff_natDegree, leadingCoeff_eq_zero]
    · have hr := resultant_ne_zero P U hc
      rw [hP, hU] at hr
      exact hr

/-- All five tests use the same parameters after specialization. -/
theorem map_openValue (φ : A →+* R) (P U : A[X]) (n : ℕ) (a b : A) :
    φ (openValue P U n a b) = openValue (P.map φ) (U.map φ) n (φ a) (φ b) := by
  simp only [openValue, _root_.map_mul, coeff_map, eval_map_apply, resultant_map_map]

namespace Parameters

/-- The polynomial defining the open neighbourhood in the coefficient space. -/
def openTest (s : Parameters A d) (n : ℕ) : MvPolynomial (Var n d) A :=
  let f : Unknowns (MvPolynomial (Var n d) A) := Unknowns.decode MvPolynomial.X
  openValue f.P₁ (f.P₁ + s.D.map MvPolynomial.C * f.B) n
    (MvPolynomial.C s.a) (MvPolynomial.C s.b)

/-- The principal open specializes to the desired test on the two quotients. -/
theorem eval₂_openTest (s : Parameters A d) (φ : A →+* R) (x : Var n d → R) :
    let f := Unknowns.decode x
    MvPolynomial.eval₂ φ x (s.openTest n) =
      openValue f.P₁ (f.P₁ + s.D.map φ * f.B) n (φ s.a) (φ s.b) := by
  let ψ := MvPolynomial.eval₂Hom φ x
  have hc : ψ.comp MvPolynomial.C = φ := by
    ext a
    simp [ψ]
  have hx : ψ ∘ MvPolynomial.X = x := by
    funext i
    simp [ψ]
  let F : Unknowns (MvPolynomial (Var n d) A) := Unknowns.decode MvPolynomial.X
  have hF : F.map ψ = Unknowns.decode x := by
    rw [show F = Unknowns.decode MvPolynomial.X from rfl, Unknowns.map_decode, hx]
  change ψ (openValue F.P₁ (F.P₁ + s.D.map MvPolynomial.C * F.B) n _ _) = _
  rw [map_openValue, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hc]
  rw [show F.P₁.map ψ = (Unknowns.decode x).P₁ from congrArg Unknowns.P₁ hF,
    show F.B.map ψ = (Unknowns.decode x).B from congrArg Unknowns.B hF]
  simp [ψ]

end Parameters

end SectionConjecture.Phase2.OuterNorm
