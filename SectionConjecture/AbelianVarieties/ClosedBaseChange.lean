import SectionConjecture.Foundations.AbVarBaseChange
import OAI.AlgebraicGeometry.Stratification.Basic
import OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents

/-! # Dimension and irreducibility of closed subsets after extending the base field -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SAV TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.ArithmeticGeometry.Models.FoundationsPullback.Constructions
open OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricFieldComponents.Construction

namespace SectionConjecture.AV

noncomputable section

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem range_reducedInclusion {X : Scheme} (Z : Closeds X) :
    Set.range (reducedClosedSubschemeι Z) = (Z : Set X) := by
  exact (Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

private def closedPullbackHomeomorph {X : Scheme} (f : X ⟶ Spec (.of k))
    (Z : Closeds X) :
    (pullback (reducedClosedSubschemeι Z ≫ f) (baseMap k L) : Scheme) ≃ₜ
      (pullback.fst f (baseMap k L) ⁻¹' (Z : Set X)) := by
  let j : Over.mk (reducedClosedSubschemeι Z ≫ f) ⟶ Over.mk f :=
    Over.homMk (reducedClosedSubschemeι Z) rfl
  let i := ((Over.pullback (baseMap k L)).map j).left
  have h := pullback_over_map_isPullback (baseMap k L) j
  haveI : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip
      (show IsClosedImmersion (reducedClosedSubschemeι Z) from inferInstance)
  have hr : Set.range i = pullback.fst f (baseMap k L) ⁻¹' (Z : Set X) := by
    change Set.range ((Over.pullback (baseMap k L)).map j).left = _
    exact (pullback_square_range_fst h).trans (congrArg (fun s =>
      pullback.fst f (baseMap k L) ⁻¹' s) (range_reducedInclusion Z))
  exact i.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

private theorem dim_preimage_baseChange_of_locallyOfFiniteType {X : Scheme}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (Z : Closeds X) :
    topologicalKrullDim (pullback.fst f (baseMap k L) ⁻¹' (Z : Set X)) =
      topologicalKrullDim (Z : Set X) := by
  let e := closedPullbackHomeomorph (L := L) f Z
  let e₀ := (reducedClosedSubschemeι Z).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_reducedInclusion Z))
  exact (e.isHomeomorph.topologicalKrullDim_eq e).symm.trans
    ((TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
      (L := L) (reducedClosedSubschemeι Z ≫ f)).trans
      (e₀.isHomeomorph.topologicalKrullDim_eq e₀))

private theorem irreducible_preimage_baseChange_of_isAlgClosed [IsAlgClosed k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) (Z : Closeds X) (hi : IsIrreducible (Z : Set X)) :
    IsIrreducible (pullback.fst f (baseMap k L) ⁻¹' (Z : Set X)) := by
  let e₀ := (reducedClosedSubschemeι Z).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_reducedInclusion Z))
  have : IrreducibleSpace (Z : Set X) := Subtype.irreducibleSpace hi
  have : IrreducibleSpace (reducedClosedSubscheme Z) := e₀.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral (Over.mk (reducedClosedSubschemeι Z ≫ f)).left := by
    change IsIntegral (reducedClosedSubscheme Z)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have h := integral_baseChange_irreducible_over_algClosed k L
    (Over.mk (reducedClosedSubschemeι Z ≫ f))
  exact isIrreducible_iff_irreducibleSpace.mpr
    ((closedPullbackHomeomorph (L := L) f Z).irreducibleSpace_iff.mp h)

variable {G : AbVar k} {S : Set G.sch.left}

/-- Extension of the base field preserves the Krull dimension of a closed subset. -/
theorem dim_preimage_baseChange (hS : IsClosed S) :
    topologicalKrullDim (pullback.fst G.sch.hom (baseMap k L) ⁻¹' S) =
      topologicalKrullDim S :=
  dim_preimage_baseChange_of_locallyOfFiniteType G.sch.hom ⟨S, hS⟩

/-- An irreducible closed subset over an algebraically closed field stays irreducible
under extension of the base field. -/
theorem irreducible_preimage_baseChange [IsAlgClosed k] (hS : IsClosed S)
    (hi : IsIrreducible S) :
    IsIrreducible (pullback.fst G.sch.hom (baseMap k L) ⁻¹' S) :=
  irreducible_preimage_baseChange_of_isAlgClosed G.sch.hom ⟨S, hS⟩ hi

/-- Extending scalars gives a surjective projection on the underlying spaces. -/
theorem surjective_baseChange_fst (G : AbVar k) :
    Function.Surjective (pullback.fst G.sch.hom (baseMap k L)) := by
  rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
  exact Set.eq_univ_of_forall fun _ => ⟨default, Subsingleton.elim _ _⟩

end

end SectionConjecture.AV
