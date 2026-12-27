import SectionConjecture.Standard.IdeleClassFormation.PlaceMaps

/-!
# Restriction to a place on explicit cochains

Write the place map on degree-two cohomology as a map of explicit cocycles.
This also changes from the Galois group of the algebraic closure used in
`resPlace` to that of the separable closure used in `unitsRepH2Equiv`.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

local instance (G M : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    ContinuousSMul G (ofDiscreteModule ℤ G M).V :=
  inferInstanceAs (ContinuousSMul G M)

private theorem explicitH2_ofDiscreteModule (G M : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] (x : H2 G M) :
    (ofDiscreteModule ℤ G M).explicitH2AddEquivContinuousCohomologyOfDiscrete x =
      explicitH2AddEquivContinuousCohomology G M x := by
  refine (TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_apply
    (ofDiscreteModule ℤ G M) x).trans ?_
  change ofDiscreteModuleRestrictScalarsIntEquiv (ofDiscreteModule ℤ G M) 2
    (explicitH2AddEquivContinuousCohomology G M x) = _
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [explicitH2AddEquivContinuousCohomology_apply]
    refine (ofDiscreteModuleRestrictScalarsIntEquiv_π (ofDiscreteModule ℤ G M) 2 _).trans ?_
    congr 1
    apply (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).iCycles_injective 2
    apply Subtype.ext
    ext g h k
    exact iCycles_ofDiscreteModuleCocyclesRestrictScalarsIntIso_hom_two_apply _ _ g h k

attribute [local instance] fact_prime_of_mem_filter_prime

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero Kb] (S : Finset ℕ) (p : S.filter Nat.Prime)
  (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]
  (ι : Kb →ₐ[K] AlgebraicClosure L)

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

local notation "G" => GalS K Kb S
local notation "Jₛ" => FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)
local notation "P" => idelePlace K Kb S p L ι
local notation "φ" => decompHomS ι (S : Set ℕ)
local notation "r" => absoluteGaloisGroupRestrictEquiv L

variable [ContinuousSMul (GalS K Kb S)
  (FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S))]

/-- On explicit cocycles use the separable Galois group at L. -/
def explicitResPlace : H2 G Jₛ →+ H2 (AbsoluteGaloisGroup L) (UnitsCoeff L) :=
  explicitMap2 G Jₛ (AbsoluteGaloisGroup L) (UnitsCoeff L) ((φ).comp (r).symm)
    ((P).comp (AddSubgroup.subtype _)) continuous_of_discreteTopology fun g x ↦ by
      have h := idelePlace_decompHomS_smul K Kb S p L ι ((r).symm g) x
      rw [ContinuousMulEquiv.apply_symm_apply] at h
      exact h

/-- The cocycle comparison intertwines the place maps with the Brauer group
identification, including the change from algebraic to separable closures. -/
theorem resPlace_explicit (x : H2 G Jₛ) :
    resPlace K Kb S p L ι (explicitH2AddEquivContinuousCohomology G Jₛ x) =
      unitsRepH2Equiv L (explicitResPlace K Kb S p L ι x) := by
  let f : Jₛ →+ (unitsRep L).V := (unitsCoeffEquivUnitsRep L).toAddMonoidHom.comp
    ((P).comp (AddSubgroup.subtype _))
  have hf (g : Field.absoluteGaloisGroup L) (m : Jₛ) : f ((φ) g • m) = g • f m :=
    (congrArg (unitsCoeffEquivUnitsRep L)
      (idelePlace_decompHomS_smul K Kb S p L ι g m)).trans
        ((unitsCoeffEquivUnitsRep_smul L g _).trans (TopRep.distribMulAction_smul _ g _).symm)
  rw [← explicitH2_ofDiscreteModule, unitsRepH2Equiv_apply]
  refine (TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map
    (ofDiscreteModule ℤ G Jₛ) (unitsRep L) φ (idelePlaceHom K Kb S p L ι) f
    (fun _ ↦ rfl) hf x).trans ?_
  apply congrArg
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [explicitResPlace]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    change f (z.val ((φ) g, (φ) h)) =
      f (z.val ((φ) ((r).symm ((r) g)), (φ) ((r).symm ((r) h))))
    rw [ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]

end SectionConjecture.Standard
