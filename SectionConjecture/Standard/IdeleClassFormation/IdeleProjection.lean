import SectionConjecture.Standard.IdeleClassFormation.SemilocalProjection

/-!
# Projection of the full idèles to the S-idèles

The finite-layer projections agree on every tower of number fields. Their direct
limit is equivariant for the absolute Galois group. Taking fixed points and restricting
to the idèles with unit coordinates away from S gives a map between the middle
terms of the two idèle sequences.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField PartI TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K] (S : Finset ℕ)

local notation "Ω" => IntermediateField K (SeparableClosure K)
local notation "Γ" => AbsoluteGaloisGroup K
local notation "J" => ClassFieldTheory.IdeleCoeff K
local notation "Jₛ" => IdeleCoeff (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S

/-- The projection of a finite layer to the S-adèles of the separable closure. -/
def projectAdeleAt (E : Ω) [NumberField E] :
    AdeleRing (𝓞 E) E →+* SAdeleRing (SeparableClosure K) S :=
  (sAdeleMap S (algebraMap E (SeparableClosure K)).toRatAlgHom).comp (adeleProjection S E)

/-- Projection at a finite layer is unchanged on extending an adèle. -/
theorem projectAdeleAt_extension (E F : Ω) [NumberField E] [NumberField F]
    [Algebra E F] [IsScalarTower E F (SeparableClosure K)] (a : AdeleRing (𝓞 E) E) :
    projectAdeleAt S F (adeleExtension (𝓞 E) E (𝓞 F) F a) = projectAdeleAt S E a := by
  rw [projectAdeleAt, RingHom.comp_apply, adeleProjection_extension, sAdeleMap_comp,
    projectAdeleAt, RingHom.comp_apply]
  congr 2
  apply AlgHom.ext
  intro x
  exact (IsScalarTower.algebraMap_apply E F (SeparableClosure K) x).symm

/-- Projection intertwines the Galois actions on a normal layer. -/
theorem projectAdeleAt_smul (E : Ω) [NumberField E] [Normal K E]
    (g : Γ) (a : AdeleRing (𝓞 E) E) :
    projectAdeleAt S E (adeleGaloisAction K E (g.restrictNormal E) a) =
      g • projectAdeleAt S E a := by
  change _ = sAdeleMap S g.toRingEquiv.toRatAlgEquiv.toAlgHom (projectAdeleAt S E a)
  rw [adeleGaloisAction_apply, projectAdeleAt, RingHom.comp_apply, adeleProjection_equiv,
    RingHom.comp_apply, sAdeleMap_comp, sAdeleMap_comp]
  congr 2
  apply AlgHom.ext
  intro x
  exact g.restrictNormal_commutes E x

/-- Projection of idèles from a finite layer to the S-idèles of the separable closure. -/
def projectIdeleAt (E : Ω) [NumberField E] : Additive (IdeleGroup (𝓞 E) E) →+ Jₛ :=
  (Units.map (projectAdeleAt S E).toMonoidHom).toAdditive

private theorem projectIdeleAt_extension (E F : Ω) [NumberField E] [NumberField F]
    [Algebra E F] [IsScalarTower E F (SeparableClosure K)] (a : IdeleGroup (𝓞 E) E) :
    projectIdeleAt S F (.ofMul (ideleExtension E F a)) = projectIdeleAt S E (.ofMul a) :=
  Additive.toMul.injective (Units.ext (projectAdeleAt_extension S E F a))

private theorem projectIdeleAt_transition
    (E F : FiniteGaloisIntermediateField K (SeparableClosure K))
    (h : E ≤ F) (a : IdeleGroup (𝓞 E) E) :
    projectIdeleAt S F.toIntermediateField (.ofMul (ideleTransition K E F h a)) =
      projectIdeleAt S E.toIntermediateField (.ofMul a) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E F (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact projectIdeleAt_extension S E.toIntermediateField F.toIntermediateField a

variable (K) in
private def ideleProjectionHom : J →+ Jₛ :=
  ClassFieldTheory.IdeleCoeff.lift K (fun E ↦ projectIdeleAt S E.toIntermediateField)
    (projectIdeleAt_transition S)

private theorem ideleProjectionHom_of (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    (a : IdeleGroup (𝓞 E) E) :
    ideleProjectionHom K S (ideleCoeffOf K E (.ofMul a)) = projectIdeleAt S E (.ofMul a) := by
  rw [ideleProjectionHom, ClassFieldTheory.IdeleCoeff.lift_ideleCoeffOf]

private theorem projectIdeleAt_smul (E : Ω) [NumberField E] [Normal K E] (g : Γ)
    (a : IdeleGroup (𝓞 E) E) :
    projectIdeleAt S E (.ofMul (Units.map (adeleGaloisAction K E (g.restrictNormal E)) a)) =
      g • projectIdeleAt S E (.ofMul a) := by
  apply Additive.toMul.injective
  apply Units.ext
  exact projectAdeleAt_smul S E g a

private theorem ideleProjectionHom_smul (g : Γ) (x : J) :
    ideleProjectionHom K S (g • x) = g • ideleProjectionHom K S x := by
  obtain ⟨E, a, rfl⟩ := exists_ideleCoeffOf_eq x
  rw [smul_ideleCoeffOf, ideleProjectionHom_of, ideleProjectionHom_of]
  exact projectIdeleAt_smul S E.toIntermediateField g a

variable (K) in
/-- The absolute Galois equivariant projection from full idèles to S-idèles. -/
def ideleProjection : J →+[Γ] Jₛ :=
  { ideleProjectionHom K S with map_smul' := ideleProjectionHom_smul S }

/-- The projection can be computed in any finite layer containing the idèle. -/
theorem ideleProjection_of (E : Ω) [NumberField E] (a : IdeleGroup (𝓞 E) E) :
    ideleProjection K S (ideleCoeffOfIntermediateField K E (.ofMul a)) =
      projectIdeleAt S E (.ofMul a) := by
  let F := FiniteGaloisIntermediateField.normalClosure K E
  have h : E ≤ F := FiniteGaloisIntermediateField.le_normalClosure K E
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E F (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← ideleCoeffOf_ideleExtension F h]
  exact (ideleProjectionHom_of S F _).trans (projectIdeleAt_extension S E F a)

/-- A principal idèle projects to the corresponding diagonal S-idèle. -/
theorem ideleProjection_principalIdele (u : UnitsCoeff K) :
    ideleProjection K S (principalIdele K u) =
      Additive.ofMul (Units.map (sAdeleDiag (SeparableClosure K) S).toMonoidHom u.toMul) := by
  let E := IntermediateField.adjoin K {(u.toMul : SeparableClosure K)}
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField E := .of_module_finite K E
  let a : Eˣ := Units.mk0 ⟨_, IntermediateField.mem_adjoin_simple_self K
    (u.toMul : SeparableClosure K)⟩ (fun h ↦ u.toMul.ne_zero (congrArg Subtype.val h))
  have ha : u = .ofMul (Units.map (algebraMap E (SeparableClosure K)).toMonoidHom a) :=
    Additive.toMul.injective (Units.ext rfl)
  rw [ha, principalIdele_ofMul_map_algebraMap, ideleProjection_of]
  apply Additive.toMul.injective
  apply Units.ext
  change projectAdeleAt S E (algebraMap E _ (a : E)) =
    sAdeleDiag _ S (algebraMap E (SeparableClosure K) (a : E))
  rw [projectAdeleAt, RingHom.comp_apply, adeleProjection_diagonal, sAdeleMap_diag]
  rfl

variable (K)

/-- Project the idèles that are units outside S to the S-idèles of the maximal
extension unramified outside S. -/
def restrictedProjection :
    restrictedIdeles (S : Set ℕ) (placesAboveS K S) →+[GalS K (SeparableClosure K) S]
      FixedPoints.addSubgroup Nₛ Jₛ :=
  { (fixedPointsMap (N := Nₛ) (ideleProjection K S)).toAddMonoidHom.comp
      (restrictedIdeles (S : Set ℕ) (placesAboveS K S)).subtype with
    map_smul' := fun g x ↦ map_smul (fixedPointsMap (N := Nₛ) (ideleProjection K S)) g x.1 }

/-- The comparison maps on units and idèles intertwine the diagonal embeddings. -/
theorem restrictedProjection_principalIdele
    (u : FixedPoints.addSubgroup Nₛ (SUnitCoeff (SeparableClosure K) S)) :
    restrictedProjection K S (restrictedPrincipalIdele (S : Set ℕ) (placesAboveS K S)
      (unitsSToRestrictedUnits K S u)) =
      fixedPointsMap (sUnitsToIdeles (SeparableClosure K) S K) u :=
  Subtype.ext (ideleProjection_principalIdele S (sUnitCoeffInclusion K S u.1))

end SectionConjecture.Standard
