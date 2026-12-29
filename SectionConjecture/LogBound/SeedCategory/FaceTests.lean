import SectionConjecture.LogBound.SeedCategory.FaceFormula

/-!
# Finite tests for the whole face map

Trmark 95–111. Read the coordinates and one rational basis of the
constant field. Agreement on these entries gives agreement on all
regular functions on the face, including the frame and connection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open OAI.AlgebraicGeometry.ZilberPink
open scoped Classical

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {I R : Type} [CommRing R] (D : Plain E I) (f : D.A →+* R)

def faceTests : Set R :=
  Set.range (f ∘ D.X) ∪ Set.range (f ∘ algebraMap E D.A ∘ Module.finBasis ℚ E)

theorem finite_faceTests [Finite I] : (faceTests D f).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem face_ext {K : Type} [Field K] [CharZero K] (a b : R →+* K)
    (eq : ∀ x ∈ faceTests D f, a x = b x) : a.comp f = b.comp f := by
  let c := f.comp (algebraMap E D.A)
  have hc : a.comp c = b.comp c := by
    have he : (a.comp c).toRatAlgHom.toLinearMap = (b.comp c).toRatAlgHom.toLinearMap := by
      apply (Module.finBasis ℚ E).ext
      intro i
      exact eq _ (Or.inr ⟨i, rfl⟩)
    exact RingHom.ext fun x => DFunLike.congr_fun he x
  apply IsLocalization.ringHom_ext (Submonoid.powers D.poly)
  apply MvPolynomial.ringHom_ext
  · intro y
    change a (f (D.alg (MvPolynomial.C y))) = b (f (D.alg (MvPolynomial.C y)))
    rw [show D.alg (MvPolynomial.C y) = algebraMap E D.A y from D.alg.commutes y]
    exact DFunLike.congr_fun hc y
  · intro i
    exact eq _ (Or.inl ⟨i, rfl⟩)

end SectionConjecture.LogBound.SeedCategory.GenericArcs
