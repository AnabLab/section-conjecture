import SectionConjecture.Standard.IdeleClassFormation.ChangeFixed
import SectionConjecture.Standard.IdeleClassFormation.ClosureCoefficients

/-!
# The S-idèle class sequence under a change of closure

The isomorphisms on S-units and idèles descend to the fixed points for
the ramification kernels. They intertwine the diagonal embeddings and
therefore give an isomorphism on the cokernels.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Limits PartI TauCeti DiscreteMod

variable {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
  [CharZero A] [CharZero B]
  (e : A ≃ₐ[K] B) (S : Finset ℕ)

local notation "G" => GalS K B S
local notation "H" => GalS K A S
local notation "φ" => (galSEquiv e S : H →ₜ* G)
local notation "N₁" => ramKernel K A S
local notation "N₂" => ramKernel K B S
local notation "J₁" => FixedPoints.addSubgroup N₁ (IdeleCoeff A S)
local notation "J₂" => FixedPoints.addSubgroup N₂ (IdeleCoeff B S)
local notation "d₁" => unitsToIdelesS K A S
local notation "d₂" => unitsToIdelesS K B S

/-- Identify the groups of S-idèles by applying the inverse isomorphism on
the global tensor factor. -/
def idelesSChange : J₂ ≃+ J₁ :=
  changeFixed e S (closureIdeleEquiv e.symm S) (closureIdeleEquiv_smul e S)

/-- Equivariance of the idèle comparison for the quotient group. -/
theorem idelesSChange_smul (g : H) (x : J₂) :
    idelesSChange e S ((φ) g • x) = g • idelesSChange e S x :=
  changeFixed_smul e S (closureIdeleEquiv e.symm S) (closureIdeleEquiv_smul e S) g x

variable [IsAlgClosure K A] [IsAlgClosure K B]

attribute [local instance] IsAlgClosure.isAlgebraic

/-- Change of closure on the discrete module of S-idèles. -/
def idelesSChangeIso : (res φ).obj (idelesS K B S) ≅ idelesS K A S :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup N₁ (IdeleCoeff A S)
  have := continuousSMul_quotient_fixedPoints_addSubgroup N₂ (IdeleCoeff B S)
  resOfEquiv φ (idelesSChange e S) (idelesSChange_smul e S)

/-- Change of closure on the discrete module of S-units. -/
def unitsSChangeIso : (res φ).obj (unitsS K B S) ≅ unitsS K A S :=
  have := continuousSMul_quotient_fixedPoints_addSubgroup N₁ (SUnitCoeff A S)
  have := continuousSMul_quotient_fixedPoints_addSubgroup N₂ (SUnitCoeff B S)
  resOfEquiv φ (changeFixed e S (closureUnitEquiv e.symm S) (closureUnitEquiv_smul e S))
    (changeFixed_smul e S (closureUnitEquiv e.symm S) (closureUnitEquiv_smul e S))

/-- The change of closure commutes with the diagonal. -/
theorem unitsToIdelesS_change :
    (res φ).map d₂ ≫ (idelesSChangeIso e S).hom = (unitsSChangeIso e S).hom ≫ d₁ := by
  apply (smooth H).ι.map_injective
  ext x
  exact Subtype.ext (closureIdeleEquiv_diagonal e.symm S _)

/-- The resulting comparison on S-idèle classes. -/
def ideleClassesSChangeIso : (res φ).obj (ideleClassesS K B S) ≅ ideleClassesS K A S :=
  PreservesCokernel.iso (res φ) d₂ ≪≫
    cokernel.mapIso ((res φ).map d₂) d₁ (unitsSChangeIso e S) (idelesSChangeIso e S)
      (unitsToIdelesS_change e S)

/-- The change of closure commutes with the map from idèles to classes. -/
theorem ideleClassesSChangeIso_mk :
    (res φ).map (cokernel.π d₂) ≫ (ideleClassesSChangeIso e S).hom =
      (idelesSChangeIso e S).hom ≫ cokernel.π d₁ := by
  unfold ideleClassesSChangeIso ideleClassesS
  rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
  simp

end SectionConjecture.Standard
