import SectionConjecture.LogBound.MarkedCharts.LineTests
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.Flat

/-!
# Descending a fixed chart for the frame covers

In the setup of trmark 189–209, 226–231 the spread is over an algebraic
extension of ℚ. Descend its étale coordinates and finitely many functions
together to one number field. The resulting ring is étale over rational
affine space. The comparison after base change is retained so that the
model can be used for the whole tower.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts
open MvPolynomial
open scoped TensorProduct

variable {E : Type} [CommRing E]

/-- Finite data for descending an étale map. In addition to the coefficients
`t`, the finite set `v` controls the image of the descended ring. To descend a
map out of that ring it suffices to check the generators and the scalars. -/
theorem descendEtale (A : Type) [CommRing A] [Algebra A E] [Algebra.Etale A E]
    (s : Set E) (hs : s.Finite) :
    ∃ t : Set A, t.Finite ∧ ∃ v : Set E, v.Finite ∧
      ∀ (F : Type) [CommRing F] [Algebra F A] [FaithfulSMul F A],
      t ⊆ Set.range (algebraMap F A) →
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra F B), Algebra.Etale F B ∧
        ∃ i : B →+* E, Function.Injective i ∧ s ⊆ Set.range i ∧
          (∀ z : F, i (algebraMap F B z) = algebraMap A E (algebraMap F A z)) ∧
          (∃ e : A ⊗[F] B ≃ₐ[A] E, ∀ x z, e (x ⊗ₜ[F] z) = algebraMap A E x * i z) ∧
          ∀ D : Subring E, v ⊆ D → (∀ z, algebraMap A E (algebraMap F A z) ∈ D) →
            ∀ z, i z ∈ D := by
  classical
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A E :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, τ, _, _, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := A) (S := E)
  refine ⟨P.coeffs ∪ ⋃ x ∈ s, ((P.σ x).coeffs : Set A),
    P.finite_coeffs.union (hs.biUnion fun _ _ => Finset.finite_toSet _),
    Set.range P.val, Set.finite_range _, ?_⟩
  intro F _ _ _ ht
  let : Algebra F E := ((algebraMap A E).comp (algebraMap F A)).toAlgebra
  have : IsScalarTower F A E := IsScalarTower.of_algebraMap_eq' rfl
  have : P.HasCoeffs F := ⟨fun _ hx => ht (.inl hx)⟩
  let B := P.ModelOfHasCoeffs F
  have hB : Algebra.Etale F B := by
    rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
    exact ⟨_, _, _, inferInstance, P.ofHasCoeffs F, hP⟩
  let e := P.tensorModelOfHasCoeffsEquiv F
  let j : B →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeRight
  let i := e.toAlgHom.toRingHom.comp j.toRingHom
  refine ⟨B, inferInstance, inferInstance, hB, i, e.injective.comp
    (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective F A)),
    ?_, ?_, ⟨e, ?_⟩, ?_⟩
  · intro x hx
    have h : ((P.σ x).coeffs : Set A) ⊆ Set.range (algebraMap F A) :=
      fun w hw => ht (.inr (Set.mem_iUnion₂.mpr ⟨x, hx, hw⟩))
    obtain ⟨y, hy⟩ := (P.σ x).mem_range_map_iff_coeffs_subset.mpr h
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    change P.tensorModelOfHasCoeffsEquiv F (1 ⊗ₜ[F] (Ideal.Quotient.mk _ y)) = x
    rw [P.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul, ← aeval_map_algebraMap A,
      hy, P.aeval_val_σ]
  · intro z
    change e (j (algebraMap F B z)) = _
    rw [j.commutes, IsScalarTower.algebraMap_apply F A (A ⊗[F] B), e.commutes]
  · intro x z
    change e _ = _ * e (1 ⊗ₜ[F] z)
    rw [← e.commutes, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  · intro D hv hz z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change P.tensorModelOfHasCoeffsEquiv F (1 ⊗ₜ[F] (Ideal.Quotient.mk _ p)) ∈ D
    rw [P.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul]
    induction p using MvPolynomial.induction_on with
    | C z => rw [aeval_C, IsScalarTower.algebraMap_apply F A E]; exact hz z
    | add _ _ hp hq => rw [map_add]; exact D.add_mem hp hq
    | mul_X _ j hp => rw [map_mul, aeval_X]; exact D.mul_mem hp (hv ⟨j, rfl⟩)

variable {k : Type} [Field k] [CharZero k] {g : ℕ}

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- An étale chart over ℚ with a faithful map to the given spread.
The same coordinates are used after extension to the ground field. -/
structure RationalChart (f : MvPolynomial (Fin g) k →+* E) where
  R : Type
  [ring : CommRing R]
  chart : MvPolynomial (Fin g) ℚ →+* R
  etale : chart.Etale
  incl : R →+* E
  inj : Function.Injective incl
  coord : ∀ j, incl (chart (X j)) = f (X j)
  F : IntermediateField ℚ k
  finite : FiniteDimensional ℚ F
  [param : Algebra (MvPolynomial (Fin g) F) R]
  param_etale : Algebra.Etale (MvPolynomial (Fin g) F) R
  chart_eq : chart = (algebraMap (MvPolynomial (Fin g) F) R).comp (algebraMap _ _)
  baseChange :
    letI := f.toAlgebra
    ∃ e : MvPolynomial (Fin g) k ⊗[MvPolynomial (Fin g) F] R ≃ₐ[MvPolynomial (Fin g) k] E,
      ∀ x z, e (x ⊗ₜ[MvPolynomial (Fin g) F] z) = f x * incl z

attribute [instance] RationalChart.ring

private theorem poly_etale (F : Type) [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (g : ℕ) :
    (algebraMap (MvPolynomial (Fin g) ℚ) (MvPolynomial (Fin g) F)).Etale := by
  have he : Algebra.Etale ℚ F := ⟨Algebra.FormallyEtale.of_isSeparable _ _,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact RingHom.Etale.isStableUnderBaseChange ℚ F (MvPolynomial (Fin g) ℚ)
    (MvPolynomial (Fin g) F) (RingHom.etale_algebraMap.mpr he)

/-- Descend the chart and every function of a prescribed finite list
to a number field containing the prescribed ground field. -/
theorem exists_rationalChart_over [Algebra.IsAlgebraic ℚ k]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] (f : MvPolynomial (Fin g) k →+* E)
    (hf : f.Etale) (s : Set E) (hs : s.Finite) :
    ∃ A : RationalChart f, F₀ ≤ A.F ∧ s ⊆ Set.range A.incl := by
  classical
  let := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin g) k) E := hf
  obtain ⟨t, ht, _, _, h⟩ := descendEtale (MvPolynomial (Fin g) k) s hs
  let b : Set k := ⋃ p ∈ t, (p.coeffs : Set k)
  have hb : b.Finite := ht.biUnion fun _ _ => Finset.finite_toSet _
  let F := IntermediateField.adjoin ℚ b ⊔ F₀
  have : Finite b := hb.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ b) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  have hF : IntermediateField.adjoin ℚ b ≤ F := le_sup_left
  have hc : t ⊆ Set.range (algebraMap (MvPolynomial (Fin g) F) (MvPolynomial (Fin g) k)) := by
    intro p hp
    rw [MvPolynomial.algebraMap_def, mem_range_map_iff_coeffs_subset]
    intro x hx
    exact ⟨⟨x, hF (IntermediateField.subset_adjoin ℚ b (Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩))⟩, rfl⟩
  obtain ⟨B, _, _, hB, i, hi, his, hcomp, he, _⟩ := h (MvPolynomial (Fin g) F) hc
  let j := algebraMap (MvPolynomial (Fin g) F) B
  let e := algebraMap (MvPolynomial (Fin g) ℚ) (MvPolynomial (Fin g) F)
  refine ⟨⟨B, j.comp e, RingHom.Etale.stableUnderComposition _ _ (poly_etale F g)
    (RingHom.etale_algebraMap.mpr hB), i, hi, ?_, F, inferInstance,
    hB, rfl, he⟩, le_sup_right, his⟩
  intro l
  change i (algebraMap _ B (e (X l))) = _
  rw [hcomp, show e (X l) = X l by simp [e], MvPolynomial.algebraMap_def, map_X]
  rfl

/-- Descend the chart and every function of a prescribed finite list
to one number field. The descended ring is étale over rational affine
space of the original dimension. -/
theorem exists_rationalChart [Algebra.IsAlgebraic ℚ k] (f : MvPolynomial (Fin g) k →+* E)
    (hf : f.Etale) (s : Set E) (hs : s.Finite) :
    ∃ A : RationalChart f, s ⊆ Set.range A.incl := by
  obtain ⟨A, _, hA⟩ := exists_rationalChart_over ⊥ f hf s hs
  exact ⟨A, hA⟩

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

/-- Retain a punctured line, its auxiliary section and a prescribed finite
set of functions in a common model. -/
theorem exists_lineChart [Algebra.IsAlgebraic ℚ k] [Nontrivial E]
    (f : MvPolynomial (Fin g) k →+* E) (hf : f.Etale) (C : PuncturedLineData E)
    (s : Set E) (hs : s.Finite) :
    ∃ (A : RationalChart f) (D : PuncturedLineData A.R),
      A.incl D.aux = C.aux ∧ A.incl '' (D.holes : Set A.R) = C.holes ∧ s ⊆ Set.range A.incl := by
  obtain ⟨A, h⟩ := exists_rationalChart f hf (s ∪ lineEntries C) (hs.union (lineEntries_finite C))
  obtain ⟨D, ha, hd⟩ := descendLine A.incl A.inj C fun _ hx => h (.inr hx)
  exact ⟨A, D, ha, hd, fun _ hx => h (.inl hx)⟩

end SectionConjecture.LogBound.MarkedCharts
