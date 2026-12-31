import SectionConjecture.Foundations.FundamentalInequality

open IsLocalRing

namespace SectionConjecture.FundamentalInequality

/-- The residue maps of three compatible valuation subrings respect the field tower. -/
theorem isScalarTower_residueAlgebra {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    {U : ValuationSubring K} {V : ValuationSubring F} {W : ValuationSubring E}
    (hKF : V.comap (algebraMap K F) = U) (hFE : W.comap (algebraMap F E) = V)
    (hKE : W.comap (algebraMap K E) = U) :
    letI := residueAlgebra hKF
    letI := residueAlgebra hFE
    letI := residueAlgebra hKE
    IsScalarTower (ResidueField U) (ResidueField V) (ResidueField W) := by
  let := residueAlgebra hKF
  let := residueAlgebra hFE
  let := residueAlgebra hKE
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  obtain ⟨a, rfl⟩ := residue_surjective c
  rw [residueAlgebra_algebraMap_residue hKE, residueAlgebra_algebraMap_residue hKF,
    residueAlgebra_algebraMap_residue hFE]
  apply congrArg (residue W)
  exact Subtype.ext (IsScalarTower.algebraMap_apply K F E a)

end SectionConjecture.FundamentalInequality
