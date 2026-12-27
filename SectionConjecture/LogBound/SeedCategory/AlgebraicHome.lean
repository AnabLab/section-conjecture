import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
import OAI.AlgebraicGeometry.ZilberPink.Period.Retract
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# An algebraic reference point in a prescribed principal open

A maximal ideal of the localization gives a point whose residue field is finite over the
coefficient field. Adjoining the imaginary unit to its image in `ℂ` gives one number field
for every evaluation. The sector covering realizes the same point as an actual mark.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedCategory

/-- A nonzero element of a finite type domain over a number field is nonzero at some complex
point whose values lie in one number field containing the coefficients and `Complex.I`. -/
theorem exists_finite_point {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Algebra E ℂ] [IsScalarTower ℚ E ℂ] {A : Type} [CommRing A] [IsDomain A] [Algebra E A]
    [Algebra.FiniteType E A] {r : A} (hr : r ≠ 0) :
    ∃ f : A →ₐ[E] ℂ, f r ≠ 0 ∧ ∃ D : IntermediateField ℚ ℂ,
      FiniteDimensional ℚ D ∧ (∀ x : E, algebraMap E ℂ x ∈ D) ∧ Complex.I ∈ D ∧
        ∀ x : A, f x ∈ D := by
  let B := Localization.Away r
  let : IsDomain B := IsLocalization.Away.isDomain B hr
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let K := B ⧸ m
  let : Field K := Ideal.Quotient.field m
  let : FiniteDimensional E K := finite_of_finite_type_of_isJacobsonRing E K
  let : Algebra ℚ K := ((algebraMap E K).comp (algebraMap ℚ E)).toAlgebra
  let : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ K := FiniteDimensional.trans ℚ E K
  let φ : K →ₐ[E] ℂ := IsAlgClosed.lift
  let g : B →ₐ[E] ℂ := φ.comp (Ideal.Quotient.mkₐ E m)
  let f : A →ₐ[E] ℂ := g.comp (IsScalarTower.toAlgHom E A B)
  have hf : f r ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit (S := B) r).map g).ne_zero
  let ψ := φ.restrictScalars ℚ
  let F : IntermediateField ℚ ℂ := ψ.fieldRange
  let I := IntermediateField.adjoin ℚ {Complex.I}
  have : FiniteDimensional ℚ F := ψ.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ I :=
    IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  let D := F ⊔ I
  have hF : F ≤ D := le_sup_left
  have hI : I ≤ D := le_sup_right
  refine ⟨f, hf, D, inferInstance, ?_,
    hI (IntermediateField.mem_adjoin_simple_self ℚ Complex.I), ?_⟩
  · intro x
    exact hF ⟨algebraMap E K x, φ.commutes x⟩
  · intro x
    exact hF ⟨Ideal.Quotient.mk m (algebraMap A B x), rfl⟩

open OAI.AlgebraicGeometry.ZilberPink Period Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- A reference mark for the common parent of the requested detectors. -/
theorem algebraic_home (Z : SystemData) (good : Z.X.Good)
    {r : Z.X.H.A} (hr : r ≠ 0) :
    ∃ (s : Z.X.H.Mark) (D : IntermediateField ℚ ℂ), FiniteDimensional ℚ D ∧
      Z.X.H.E ≤ D ∧ Complex.I ∈ D ∧ Z.X.H.loc s r ≠ 0 ∧ Z.X.Here s ∧
      ∀ a, Z.X.H.loc s a ∈ D := by
  obtain ⟨f, hfr, D, hD, hE, hI, hfD⟩ := exists_finite_point (E := Z.X.H.E) hr
  let p : Z.X.H.Pt := Sol.equivAlgHom.symm f
  have hp : Z.X.coords p ∈ Z.X.base := ⟨p, rfl⟩
  obtain ⟨s, hs, hplace⟩ := good.exists_here hp
  have hloc : Z.X.H.loc s = p := good.isEmbedding_coords.injective hplace
  have heval (a : Z.X.H.A) : Z.X.H.loc s a = f a := by
    simp only [hloc, p, Sol.equivAlgHom_symm_apply]
  refine ⟨s, D, hD, ?_, hI, ?_, hs, ?_⟩
  · intro x hx
    exact hE ⟨x, hx⟩
  · simpa only [heval] using hfr
  · intro a
    simpa only [heval] using hfD a

end SectionConjecture.LogBound.SeedCategory
