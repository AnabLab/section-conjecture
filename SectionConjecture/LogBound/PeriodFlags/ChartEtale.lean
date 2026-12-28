import SectionConjecture.LogBound.PeriodFlags.ChartInjective
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A principal étale open for the prescribed chart

The chart coordinates are fixed in advance. The extension of fraction
fields is algebraic in characteristic zero, hence separable. This gives
formal étaleness at the generic point, which spreads to a principal open.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags.ChartField

open MvPolynomial nonZeroDivisors

section Generic

variable (R A : Type) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra.IsAlgebraic R A]

/-- An algebraic extension of domains in characteristic zero is formally
étale at the generic point of the upper domain. -/
theorem isEtaleAt_bot_of_algebraic (hi : Function.Injective (algebraMap R A)) :
    Algebra.IsEtaleAt R (⊥ : Ideal A) := by
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hi
  let := FractionRing.liftAlgebra R (FractionRing A)
  have := FractionRing.isScalarTower_liftAlgebra R (FractionRing A)
  have : Algebra.IsAlgebraic R (FractionRing A) :=
    (IsFractionRing.isAlgebraic_iff' R A (FractionRing A)).mp inferInstance
  have : Algebra.IsAlgebraic (FractionRing R) (FractionRing A) :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff R (FractionRing R) (FractionRing A)).mp
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have : Algebra.FormallyEtale R (FractionRing R) := .of_isLocalization R⁰
  have : Algebra.FormallyEtale (FractionRing R) (FractionRing A) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale R (FractionRing A) :=
    .comp R (FractionRing R) (FractionRing A)
  have : IsLocalization A⁰ (Localization.AtPrime (⊥ : Ideal A)) := by
    have he : A⁰ = (⊥ : Ideal A).primeCompl := by
      ext
      simp [Ideal.primeCompl]
    rw [he]
    infer_instance
  exact Algebra.FormallyEtale.of_equiv
    ((IsLocalization.algEquiv A⁰ (FractionRing A)
      (Localization.AtPrime (⊥ : Ideal A))).restrictScalars R)

end Generic

variable {ι A K : Type} [Finite ι] [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [Field K] [Algebra ℚ K]

/-- Invert a single nonzero element of the original algebra to obtain an
étale algebra over the polynomial ring in the given coordinates. -/
theorem exists_etale_away (f : A →+* K) (hf : Function.Injective f)
    (x : ι → A) (basis : IsTranscendenceBasis ℚ (fun j => f (x j))) :
    letI := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] A).toRingHom.toAlgebra
    ∃ s : A, s ≠ 0 ∧ Algebra.Etale (MvPolynomial ι ℚ) (Localization.Away s) := by
  let m : MvPolynomial ι ℚ →ₐ[ℚ] A := aeval x
  let := m.toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial ι ℚ) A :=
    .of_algebraMap_eq fun q => (m.commutes q).symm
  have : Algebra.FinitePresentation (MvPolynomial ι ℚ) A :=
    Algebra.FinitePresentation.of_finiteType.mp
      (Algebra.FiniteType.of_restrictScalars_finiteType ℚ (MvPolynomial ι ℚ) A)
  have : Algebra.IsAlgebraic (MvPolynomial ι ℚ) A := coordinate_algebraic f hf x basis
  let ff : A →ₐ[ℚ] K := ⟨f, f.map_rat_algebraMap⟩
  have hx : IsTranscendenceBasis ℚ x := IsTranscendenceBasis.of_comp ff hf basis
  have : Algebra.IsEtaleAt (MvPolynomial ι ℚ) (⊥ : Ideal A) :=
    isEtaleAt_bot_of_algebraic (MvPolynomial ι ℚ) A hx.1
  obtain ⟨s, hs, he⟩ :=
    Algebra.exists_etale_of_isEtaleAt (R := MvPolynomial ι ℚ) (⊥ : Ideal A)
  exact ⟨s, by simpa only [Ideal.mem_bot] using hs, he⟩

end SectionConjecture.LogBound.PeriodFlags.ChartField
