import SectionConjecture.Standard.GeomFieldGalois
import SectionConjecture.Standard.InvariantDivisorDescent
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The period of a curve over a p-adic field

A rational point of the Picard scheme is a geometric divisor class fixed by Galois.
Its representatives need not descend to the ground field. The positive generator of
the degrees of such classes is the period (Stix, arXiv:0802.4125, §§1.4 and 2.1).
-/

namespace SectionConjecture.Standard

open AbelKummer ConstantExtension
open scoped TensorProduct

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- A geometric divisor of degree `d` whose class is Galois invariant. For every
automorphism of the constants, the translate differs from the original divisor by a
principal divisor. See Stix, arXiv:0802.4125, §2.1. -/
def HasInvariantDivisorClassOfDegree (hF : IsCurveFunctionField k F) (d : ℤ) : Prop :=
  letI := isFractionRing_geomField k F hF
  let hL := isCurveFunctionField_geomField hF
  letI : Algebra.EssFiniteType (Kbar k F) (geomField k F) :=
    IntermediateField.fg_top_iff.mp hL.fg
  let h : TauCeti.IsFunctionField (Kbar k F) (geomField k F) :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one
  ∃ D : TauCeti.Divisor (Kbar k F) (geomField k F), TauCeti.Divisor.degree D = d ∧
    ∀ σ : Kbar k F ≃ₐ[k] Kbar k F, ∃ f : (geomField k F)ˣ,
      TauCeti.Divisor.principal h f =
        transport σ.toRingEquiv (extendConstants (E := F) (L := geomField k F) σ)
          (extendConstants_algebraMap_const σ) D - D

/-- The period is the least positive degree of a Galois-invariant geometric divisor class,
equivalently the positive generator of the subgroup of those degrees. -/
def IsCurvePeriod (hF : IsCurveFunctionField k F) (P : ℕ) : Prop :=
  0 < P ∧ HasInvariantDivisorClassOfDegree hF P ∧
    ∀ d : ℤ, HasInvariantDivisorClassOfDegree hF d → (P : ℤ) ∣ d

/-- **Standard result.** J. Stix, *On the period-index problem in light of the section
conjecture*, Amer. J. Math. 132 (2010), 157–180, arXiv:0802.4125, Corollary 14 (§5.2).
A smooth projective curve over a finite extension of `ℚ_p` whose fundamental exact sequence
splits has period a power of `p`. The proof uses vanishing of the Brauer obstruction on
torsion (Proposition 12), Mattuck's theorem and local duality (Theorem 9).

Searched Mathlib, openai/math, TauCeti, Stacks and the other pinned libraries for the
period and for the Brauer obstruction of a curve with a section. No such result was found.
This needs further decomposition. -/
theorem exists_period_eq_prime_pow_of_section (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hF : IsCurveFunctionField k F) (s : GaloisSection k F) :
    ∃ n : ℕ, IsCurvePeriod hF (p ^ n) := by
  sorry

end SectionConjecture.Standard
