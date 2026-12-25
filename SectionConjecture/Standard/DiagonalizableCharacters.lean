import SectionConjecture.Standard.ConstantCharacters
import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.AffineCharacterGroups
import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.RepresentationMorphisms
import OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.HopfSubquotientCharacterBound
import OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.MultiplicativeDual
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Diagonalizable

/-!
# Splitting off a diagonalizable group

For a finite abelian group `M`, the Cartier dual of `Spec k[M]` is étale and its
group of rational points is `M`. This identifies the diagonalizable factor in
`exists_split_cartier` from the point group of the original finite group scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianScheme.CartierDuality
open AffineCharacterGroups.Construction
  (characterRepresentativeAffineIso groupLikeMulEquivSchemeCharacters
    multiplicativeGroupScheme_commutative)
open AffinePullback.Construction.Schemes (multiplicativeGroupOverSpecIso)
open CharacterMultiplicationMul.Construction.CharacterMultiplication (homCongrMulEquiv)
open CharacterMultiplicationMul.Construction.Schemes (testCharacterMulEquiv)
open Characters.Construction (affineHopfGroupScheme)
open FiniteLocallyFreeCoordinates.Construction (finiteLocallyFree_spec_iff)
open GroupRepresentatives.Construction.Schemes (CharacterGroupRepresentation)
open OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.HopfSubquotientCharacterBound.Construction
  (monoidAlgebraBasisCharacter monoidAlgebraBasisCharacter_surjective)
open OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.MultiplicativeDual.Construction
  (diagonalizableCartierCoordinates diagonalizableCartierDual_etale)
open OAI.AlgebraicGeometry.CartierDuality.PolarizedTorsion.Construction
  (cartierDualGroupRepresentation cartierDualGroupScheme)
open OAI.AlgebraicGeometry.Picard.Homomorphisms.Diagonalizable.Construction (diagonalizableGroup)

namespace SectionConjecture.Standard.MultiplicativeTorsion

variable (k M : Type) [Field k] [CommGroup M]

local notation "S" => Spec (CommRingCat.of k)
local notation "P" => Over.mk (𝟙 S)
local notation "G" => affineHopfGroupScheme k (MonoidAlgebra k M)

/-- The basis characters give all the points of the dual in the multiplicative
torsion argument (`splitlocal.tex`, lines 197–199). -/
private def diagonalizableDualPoints (D : CharacterGroupRepresentation S G) :
    M ≃* (P ⟶ D.dual.X) := by
  have hinj : Function.Injective (monoidAlgebraBasisCharacter k M) := by
    intro x y h
    exact MonoidAlgebra.of_injective (R := k) (M := M) (congrArg GroupLike.val h)
  let basis := MulEquiv.ofBijective (monoidAlgebraBasisCharacter k M)
    ⟨hinj, monoidAlgebraBasisCharacter_surjective k M⟩
  let i : (Over.pullback (𝟙 S)).mapGrp.obj G ≅ G :=
    (Functor.mapGrpNatIso Over.pullbackId).app G ≪≫ Functor.mapGrpIdIso.app G
  letI := multiplicativeGroupScheme_commutative k
  let chars := (D.sectionEquiv P).trans ((testCharacterMulEquiv S G P).trans
    (homCongrMulEquiv i (multiplicativeGroupOverSpecIso k)))
  exact (basis.trans (groupLikeMulEquivSchemeCharacters k (MonoidAlgebra k M))).trans chars.symm

/-- The dual is étale since its coordinate ring is the function ring on `M`
(`intnorms.tex`, lines 113–126). -/
private theorem diagonalizableDual_etale [Finite M] (D : CharacterGroupRepresentation S G) :
    Etale D.dual.X.hom := by
  let i : D.dual.X ≅ (diagonalizableCartierCoordinates k M).dualGroup.X :=
    (Grp.forget _).mapIso (characterRepresentativeAffineIso k (MonoidAlgebra k M) D)
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget S).map i.hom))
  have : Etale (diagonalizableCartierCoordinates k M).dualGroup.X.hom :=
    (diagonalizableCartierDual_etale k M)
  rw [← i.hom.w]
  infer_instance

/-- If `H(k) ≃* M`, the diagonalizable group `Spec k[M]` splits off the Cartier dual
of `H`. This gives the multiplicative factor for the dual Frobenius argument
(`splitlocal.tex`, lines 197–199, and `intnorms.tex`, lines 113–126). -/
theorem exists_split_diagonalizable [Finite M] [IsAlgClosed k] (H : Grp (Over S))
    [IsCommMonObj H.X] [IsFinite H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (e : (P ⟶ H.X) ≃* M) :
    ∃ (j : G ⟶ cartierDualGroupScheme S H) (r : cartierDualGroupScheme S H ⟶ G),
      j ≫ r = 𝟙 G := by
  have : IsCommMonObj (G).X := inferInstanceAs (IsCommMonObj (diagonalizableGroup k M))
  have h : IsFinite (G).X.hom ∧ Flat (G).X.hom ∧ LocallyOfFinitePresentation (G).X.hom :=
    (finiteLocallyFree_spec_iff k (MonoidAlgebra k M)).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨hfin, hflat, hfp⟩ := h
  let D := cartierDualGroupRepresentation S G
  have : Etale (cartierDualGroupScheme S G).X.hom := diagonalizableDual_etale k M D
  exact exists_split_cartier G H (e.trans (diagonalizableDualPoints k M D))

end SectionConjecture.Standard.MultiplicativeTorsion
