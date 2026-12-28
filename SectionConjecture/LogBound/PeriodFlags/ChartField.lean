import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Comparing a formal chart with an algebraic coefficient field

An injective expansion of the regular ring into a characteristic-zero
domain suffices. Extend the coordinate derivations first to the fraction
field, then to its algebraic closure. The coefficient field need only be
algebraic over the regular ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags.ChartField

section Etale

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra A B] [IsScalarTower ℚ A B] [Algebra.FormallyEtale A B]

/-- Base change of the functional on differentials. -/
def prolong (d : Derivation ℚ A A) : Derivation ℚ B B :=
  let f := ((Algebra.linearMap A B).compDer d).liftKaehlerDifferential.liftBaseChange B
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ A B
  (f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D ℚ B)

theorem prolong_apply (d : Derivation ℚ A A) (a : A) :
    prolong (B := B) d (algebraMap A B a) = algebraMap A B (d a) := by
  change ((Algebra.linearMap A B).compDer d).liftKaehlerDifferential.liftBaseChange B
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ A B).symm
      (KaehlerDifferential.D ℚ B (algebraMap A B a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp

end Etale

variable (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]

/-- The ambient field is chosen independently of the return and the
embedding of the regular ring. -/
abbrev FieldOf := AlgebraicClosure (FractionRing A)

/-- Canonical inclusion of formal series. -/
def includeRing : A →+* FieldOf A :=
  (algebraMap (FractionRing A) (FieldOf A)).comp (algebraMap A (FractionRing A))

omit [Algebra ℚ A] in
theorem includeRing_injective : Function.Injective (includeRing A) :=
  (algebraMap (FractionRing A) (FieldOf A)).injective.comp (IsFractionRing.injective A _)

theorem extend_derivation (d : Derivation ℚ A A) :
    ∃ D : Derivation ℚ (FieldOf A) (FieldOf A), ∀ x, D (includeRing A x) = includeRing A (d x) := by
  let : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let : Algebra.FormallyEtale (FractionRing A) (FieldOf A) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  refine ⟨prolong (prolong (B := FractionRing A) d), ?_⟩
  intro x
  rw [includeRing, RingHom.comp_apply, prolong_apply, prolong_apply, RingHom.comp_apply]

variable {A} {R K : Type} [CommRing R] [Field K]

omit [Algebra ℚ A] in
theorem embed (f : R →+* K) (inj : Function.Injective f)
    (alg : letI := f.toAlgebra; Algebra.IsAlgebraic R K)
    (ρ : R →+* A) (hρ : Function.Injective ρ) :
    ∃ σ : K →+* FieldOf A, ∀ x, includeRing A (ρ x) = σ (f x) := by
  let : IsDomain R := inj.isDomain _
  let := f.toAlgebra
  let := ((includeRing A).comp ρ).toAlgebra
  let : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  let : Module.IsTorsionFree R (FieldOf A) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr ((includeRing_injective A).comp hρ)
  let : Algebra.IsAlgebraic R K := alg
  let σ : K →ₐ[R] FieldOf A := IsAlgClosed.lift
  exact ⟨σ.toRingHom, fun x => (σ.commutes x).symm⟩

end SectionConjecture.LogBound.PeriodFlags.ChartField
