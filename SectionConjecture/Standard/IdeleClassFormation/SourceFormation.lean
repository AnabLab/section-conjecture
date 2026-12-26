import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.ClassFormation
import SectionConjecture.Standard.IdeleClassFormation.ContinuousVanishing
import SectionConjecture.Standard.IdeleClassFormation.CyclotomicIndex
import SectionConjecture.Standard.IdeleClassFormation.ExtInvariant

/-!
# The class formation of S-idèle classes

Apply the quotient theorem to the global class formation, using cyclotomic
extensions for the required orders of finite quotients. Then transfer the
formation to S-idèle classes by projection. The same invariant works for
every prime in S.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian NumberField PartI DiscreteMod QuotientLayer TauCeti
  TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "q" => ContinuousMonoidHom.quotientMk Nₛ
local notation "M" => FixedPoints.addSubgroup Nₛ (IdeleClassCoeff K)
local notation "C" => ShortComplex.X₃ (restrictedSequence K S)
local notation "Cₛ" => ideleClassesS K (SeparableClosure K) S

/-- The full idèle classes fixed by the ramification kernel as coefficients for
the quotient of the global class formation. -/
def classCoefficients : FixedCoefficients q (globalFormation K) M where
  incl := (M).subtype
  injective := (M).subtype_injective
  smul _ _ := rfl
  of_fixed a ha := by
    have h : a ∈ M := by
      intro g
      exact ha g.val ((QuotientGroup.eq_one_iff g.val).mpr g.2)
    exact ⟨⟨a, h⟩, rfl⟩

/-- The global invariant on full idèle classes fixed by the ramification kernel. -/
def restrictedInvariant (U : Subgroup G) : cohSub U C 2 →+ AddCircle (1 : ℚ) :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (IdeleClassCoeff K)
  (classCoefficients K S).extInv (globalClassFormation K)
    (ideleClassCoeffEquivGlobalFormation K) (ideleClassCoeffEquivGlobalFormation_smul K) U

/-- The full idèle classes fixed by the ramification kernel form a p-class
formation for every prime in S. -/
theorem isPClassFormation_restricted {p : ℕ} (hpS : p ∈ S) (hp : p.Prime) :
    IsPClassFormation p C (restrictedInvariant K S) :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (IdeleClassCoeff K)
  (classCoefficients K S).isPClassFormation QuotientGroup.mk_surjective
    (globalClassFormation K) (ideleClassCoeffEquivGlobalFormation K)
    (ideleClassCoeffEquivGlobalFormation_smul K) p
    (exists_openNormalSubgroup_pow_dvd_index K (SeparableClosure K) S hp hpS)

/-- The invariant for S-idèle classes, transported by the projection. -/
def ideleClassesSInvariant (U : Subgroup G) : cohSub U Cₛ 2 →+ AddCircle (1 : ℚ) :=
  transportInvariant (classProjection K S) (restrictedInvariant K S) U

/-- The p-class formation axiom for S-idèle classes, with the same invariant
for all primes in S. -/
theorem isPClassFormation_ideleClassesS {p : ℕ} (hpS : p ∈ S) (hp : p.Prime) :
    IsPClassFormation p Cₛ (ideleClassesSInvariant K S) :=
  isPClassFormation_ideleClassesS_of_restricted K S _ (isPClassFormation_restricted K S hpS hp)

end SectionConjecture.Standard
