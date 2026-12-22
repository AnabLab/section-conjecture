import SectionConjecture.AbelianVarieties.Subvariety.Smooth
import SectionConjecture.AbelianVarieties.ProductChart
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Dimension of the product in Proposition 7.4

An irreducible finite-type scheme over a field has the dimension of
each of its nonempty open affine patches. On a product of patches
we apply the dimension formula for the tensor product.
-/

open SAV CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits (pullback pullbackRightPullbackFstIso)
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G B : AbVar k}

namespace Subvariety

variable [IsAlgClosed k] (H : Subvariety G) (B : AbVar k)

instance model_integral : AlgebraicGeometry.IsIntegral H.model.left := by
  have : IsLocallyNoetherian H.model.left := LocallyOfFiniteType.isLocallyNoetherian H.model.hom
  have : ∀ z : H.model.left, IsRegularLocalRing (H.model.left.presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth H.model.hom
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

theorem irreducible : IsIrreducible H.carrier :=
  isIrreducible_iff_irreducibleSpace.mpr (H.modelHomeomorph.irreducibleSpace_iff.mp inferInstance)

instance prod_integral : AlgebraicGeometry.IsIntegral (H.model ⊗ B.sch).left := by
  have : IsLocallyNoetherian H.model.left := LocallyOfFiniteType.isLocallyNoetherian H.model.hom
  change AlgebraicGeometry.IsIntegral (pullback H.model.hom B.sch.hom)
  infer_instance

omit [IsAlgClosed k] in
theorem chart_dimension {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [IrreducibleSpace X.left] {R : Type} [CommRing R] [Algebra k R] [Nontrivial R]
    (j : spec k R ⟶ X) [IsOpenImmersion j.left] :
    topologicalKrullDim X.left = ringKrullDim R := by
  have : Nonempty (spec k R).left := inferInstanceAs (Nonempty (PrimeSpectrum R))
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    X.hom j.left.isOpenEmbedding).symm

omit [IsAlgClosed k] in
theorem has_chart (X : Over (Spec (.of k))) [Nonempty X.left] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : Nontrivial R)
      (j : spec k R ⟶ X), IsOpenImmersion j.left := by
  obtain ⟨x⟩ := ‹Nonempty X.left›
  obtain ⟨R, r, a, j, hj, p, _⟩ := SAV.exists_spec_patch (X := X) x
  change PrimeSpectrum R at p
  have : Nontrivial R := ⟨0, 1, fun h => p.asIdeal.one_notMem (h ▸ p.asIdeal.zero_mem)⟩
  exact ⟨R, r, a, this, j, hj⟩

theorem model_prod_dim :
    topologicalKrullDim (H.model ⊗ B.sch).left = H.dim + B.dim := by
  have : AlgebraicGeometry.IsIntegral B.sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton B.sch.hom
  obtain ⟨R, _, _, _, r, hr⟩ := has_chart H.model
  obtain ⟨S, _, _, _, s, hs⟩ := has_chart B.sch
  have := SAV.finiteType_patch r
  have := SAV.finiteType_patch s
  have := Algebra.FiniteType.isNoetherianRing k R
  have hopen : IsOpenImmersion (r ⊗ₘ s).left := by
    rw [Over.tensorHom_left]
    exact IsOpenImmersion.pullbackMap hr hs r.w.symm s.w.symm
  have hspec : IsOpenImmersion (specProd k R S).left := by
    rw [specProd_left]
    infer_instance
  let j := specProd k R S ≫ (r ⊗ₘ s)
  have : IsOpenImmersion j.left := IsOpenImmersion.comp (specProd k R S).left (r ⊗ₘ s).left
  have : LocallyOfFiniteType (H.model ⊗ B.sch).hom := by
    rw [← (fst H.model B.sch).w, Over.fst_left]
    infer_instance
  change _ = H.dim + topologicalKrullDim B.sch.left
  rw [chart_dimension j, ← H.model_dim, chart_dimension r, chart_dimension s]
  exact TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType R S

end Subvariety

end
end SectionConjecture.AV
