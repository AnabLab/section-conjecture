import SectionConjecture.LogBound.PolynomialCopies.Variables

/-!
# Preservation under changes of logarithm coordinates

Sections 14 and 18. Extra variables are selected at an
existing logarithm. Their difference with the anchor has the
same linear factor and no constant term after substitution.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A Y I Q : Type} [CommRing A] (y : Y)

variable [Fintype I] {U : MvPolynomial (Y ⊕ I) A →ₐ[A] MvPolynomial (Y ⊕ I) A}
  {T : MvPolynomial Y A →ₐ[A] MvPolynomial Y A} {u : A}

/-- A common multiplier can be taken outside the packed polynomial. -/
theorem common (u : A) (P : I → MvPolynomial Y A) :
    join y (fun i => u • P i) = u • join y P := by
  simp only [join, term, map_smul, mul_smul_comm, Finset.smul_sum]

/-- For a substitution preserving the old variables and multiplying each
difference by u, the larger polynomial picks up exactly one factor u. -/
theorem interchange (hu : ∀ j, U (X (.inl j)) = rename Sum.inl (T (X j)))
    (hv : ∀ i, U (X (.inr i) - X (.inl y)) = C u * (X (.inr i) - X (.inl y)))
    (P : I → MvPolynomial Y A) :
    U (join y P) = u • join y (fun i => T (P i)) := by
  have he : U.comp (rename Sum.inl) = (rename Sum.inl).comp T := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, hu]
  rw [join, map_sum, join, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [term, map_mul, hv, ← AlgHom.comp_apply, he, AlgHom.comp_apply,
    mul_assoc, term, smul_eq_C_mul]

/-- Translation causes no additional factor. -/
theorem shift (v : Y → A) (P : I → MvPolynomial Y A) :
    translate (v ∘ fold y I) (join y P) = join y fun i => translate v (P i) := by
  refine (interchange y (T := translate v) (u := 1) ?_ ?_ P).trans (one_smul _ _)
  · intro j
    simp [translate_X, fold]
  · intro i
    simp [translate_X, fold]

end
end SectionConjecture.LogBound.PolynomialCopies
