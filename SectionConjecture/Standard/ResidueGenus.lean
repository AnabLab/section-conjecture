import SectionConjecture.Standard.GenusMonotonicity
import SectionConjecture.Standard.ResidueDichotomy
import SectionConjecture.Standard.ResidueTower
import SectionConjecture.Standard.ResolutionNonsingularities
import SectionConjecture.Standard.SylowValuation

/-!
# Genus of a residue curve in a finite extension

For §4, `lem:etale-collars`, of *The p-adic section conjecture* (6 October
2026). We allow arbitrary valuations, including those trivial on the constants.
-/

namespace SectionConjecture.Standard

open IsLocalRing FundamentalInequality

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F]

private theorem residueGenus_eq {U : ValuationSubring K} {V : ValuationSubring F}
    (h : V.comap (algebraMap K F) = U) :
    letI := residueAlgebra h
    residueGenus (algebraMap K F) V = genus (ResidueField U) (ResidueField V) := by
  subst U
  rfl

variable [Algebra F E] [Algebra K E] [IsScalarTower K F E] [FiniteDimensional F E]
  [IsAlgClosed K]

/-- When the bottom residue extension is algebraic, both residue fields
coincide with the field of constant residues. -/
private theorem genus_eq_of_algebraic [Algebra.IsAlgebraic K F] :
    genus K F = genus K E := by
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.trans K F E
  let e (A : Type) [Field A] [Algebra K A] [Algebra.IsAlgebraic K A] : K ≃+* A :=
    RingEquiv.ofBijective (algebraMap K A) IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [genus_eq_tauCeti, genus_eq_tauCeti]
  refine Curves.genus_eq_of_ringEquiv (RingEquiv.refl K) ((e F).symm.trans (e E)) ?_
  intro c
  exact congrArg (e E) ((e F).symm_apply_apply c)

/-- In a finite extension of a one-variable function field over algebraically
closed constants the genus of the residue field can only increase. -/
theorem residueGenus_le_of_finite (hF : IsCurveFunctionField K F)
    {V : ValuationSubring F} {W : ValuationSubring E} (h : W.comap (algebraMap F E) = V) :
    residueGenus (algebraMap K F) V ≤ residueGenus (algebraMap K E) W := by
  let U := V.comap (algebraMap K F)
  have hV : V.comap (algebraMap K F) = U := rfl
  have hW : W.comap (algebraMap K E) = U := by
    rw [IsScalarTower.algebraMap_eq K F E, ← ValuationSubring.comap_comap, h, hV]
  let := residueAlgebra hV
  let := residueAlgebra h
  let := residueAlgebra hW
  have := isScalarTower_residueAlgebra hV h hW
  have := FundamentalInequality.finiteDimensional h
  have : IsAlgClosed (ResidueField U) := SylowValuation.isAlgClosed_residueField U
  have : Algebra.EssFiniteType K F := IntermediateField.fg_top_iff.mp hF.fg
  have ht : TauCeti.IsFunctionField K F :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hF.trdeg_eq_one
  rw [residueGenus_eq hV, residueGenus_eq hW]
  rcases isAlgebraic_or_isFunctionField_residue ht hV with ha | hf
  · exact genus_eq_of_algebraic.le
  · exact genus_le_of_finite hf

end SectionConjecture.Standard
