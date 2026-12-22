import SectionConjecture.AbelianVarieties.Subvariety.Smooth
import SectionConjecture.AbelianVarieties.Locus
import TauCeti.RingTheory.Smooth.Regular

/-!
# Affine charts of the reduced subgroup

The quotient by the vanishing ideal is an actual chart on the reduced
subgroup. Its coordinate ring is regular and its dimension is bounded
by the dimension of the subgroup.
-/

open SAV CategoryTheory AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.AlgebraicGeometry.Albanese.Construction
open scoped MonObj

namespace SectionConjecture.AV.Subvariety

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} (A : Subvariety G)

open Limits PrimeSpectrum

/-- Reduced closed subschemes with the same support coincide. -/
def isoOfRange {X Y Z : Scheme} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsReduced X] [IsReduced Y]
    (h : Set.range i = Set.range j) : X ≅ Y where
  hom := ReducedFactor.factorThroughClosed j i h.le
  inv := ReducedFactor.factorThroughClosed i j h.ge
  hom_inv_id := by apply (cancel_mono i).mp; simp
  inv_hom_id := by apply (cancel_mono j).mp; simp

/-- The intersection with the chart is an open subscheme of the
reduced subgroup, in the coordinates of the ambient variety. -/
theorem quotient_patch (C : Chart G) :
    ∃ j : spec k (C.R ⧸ C.vanishing A.carrier) ⟶ A.model,
      IsOpenImmersion j.left ∧
      j ≫ A.inclusion = specMap (Ideal.Quotient.mkₐ k (C.vanishing A.carrier)) ≫ C.inclusion := by
  let I := C.vanishing A.carrier
  let i := (specMap (Ideal.Quotient.mkₐ k I)).left
  have hi : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk I))
      Ideal.Quotient.mk_surjective
  have hx : IsReduced (spec k (C.R ⧸ I)).left := by
    apply (affine_isReduced_iff _).mpr
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_vanishingIdeal _)
  let f := C.inclusion.left
  let g := A.inclusion.left
  have hy : IsReduced (pullback f g) := isReduced_of_isOpenImmersion (pullback.snd f g)
  have he : Set.range i = Set.range (pullback.fst f g) := by
    rw [Scheme.Pullback.range_fst]
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      C.inclusion.left ⁻¹' Set.range A.inclusion.left
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      A.range_inclusion]
    exact (zeroLocus_vanishingIdeal_eq_closure _).trans
      (A.closed.preimage C.inclusion.left.continuous).closure_eq
  let e := isoOfRange i (pullback.fst f g) he
  let j := e.hom ≫ pullback.snd f g
  have hj : j ≫ A.inclusion.left = i ≫ C.inclusion.left := by
    change (e.hom ≫ pullback.snd f g) ≫ g = i ≫ f
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (fun u => u ≫ f) (ReducedFactor.factorThroughClosed_comp _ _ he.le)
  have hj' : j ≫ A.model.hom = (spec k (C.R ⧸ I)).hom := by
    rw [← A.inclusion.w, ← Category.assoc, hj, Category.assoc, C.inclusion.w]
    exact (specMap (Ideal.Quotient.mkₐ k I)).w
  exact ⟨Over.homMk j hj', show IsOpenImmersion j by unfold j; infer_instance,
    by ext1; exact hj⟩

theorem quotient_dim (C : Chart G) :
    ringKrullDim (C.R ⧸ C.vanishing A.carrier) ≤ A.dim := by
  obtain ⟨j, hj, _⟩ := A.quotient_patch C
  rw [← topologicalKrullDim_eq_ringKrullDim, ← A.model_dim]
  exact j.left.isOpenEmbedding.isInducing.topologicalKrullDim_le

variable [IsAlgClosed k]

theorem quotient_smooth (C : Chart G) :
    Algebra.Smooth k (C.R ⧸ C.vanishing A.carrier) := by
  obtain ⟨j, hj, _⟩ := A.quotient_patch C
  have hs : Smooth (spec k (C.R ⧸ C.vanishing A.carrier)).hom := by
    rw [← j.w]
    infer_instance
  exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)

theorem quotient_regular (C : Chart G) :
    IsRegularRing (C.R ⧸ C.vanishing A.carrier) := by
  have := A.quotient_smooth C
  exact TauCeti.IsRegularRing.of_smooth (R := k)

end
end SectionConjecture.AV.Subvariety
