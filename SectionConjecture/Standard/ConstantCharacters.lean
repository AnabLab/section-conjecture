import OAI.AlgebraicGeometry.CartierDuality.PolarizedTorsion
import OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.Finite.GroupRetraction

/-!
# Splitting off a Cartier dual by rational points

Over an algebraically closed field, a finite group scheme retracts onto its constant
group of points. Identifying these points with those of an étale Cartier dual gives
a split quotient, which dualizes to a split injection.
-/

open AlgebraicGeometry CategoryTheory
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.CartierDuality.PolarizedTorsion.Construction
  (cartierDualGroupRepresentation cartierDualGroupScheme cartierBidualEvaluation
    cartierBidualEvaluation_isIso_affine)
open OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.ConstantGroupMap.CM
  (groupMap groupMap_points)
open OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.Finite.GroupRetraction.CM
  (groupRetraction)
open OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.Finite.PointRetraction.CM
  (retraction retraction_points)
open OAI.AlgebraicGeometry.HodgeConjecture.HeckeCycles.Finite.SchemePoints.CM (pointsEquiv)
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced.Construction
  (isReduced_smooth_over_field)

namespace SectionConjecture.Standard.MultiplicativeTorsion

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Lift a homomorphism of point groups through the constant quotient of the source
in the multiplicative torsion argument (`splitlocal.tex`, lines 197–199). -/
private theorem exists_lift_points (X Y : Grp (Over (Spec (.of k)))) [IsFinite X.X.hom]
    (a : (Over.mk (𝟙 (Spec (.of k))) ⟶ X.X) →* (Over.mk (𝟙 (Spec (.of k))) ⟶ Y.X)) :
    ∃ f : X ⟶ Y, ∀ x : Over.mk (𝟙 (Spec (.of k))) ⟶ X.X, x ≫ f.hom.hom = a x := by
  refine ⟨groupRetraction X ≫ groupMap _ _ Y a, fun x => ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc]
  change (x ≫ retraction X.X) ≫ (groupMap _ _ Y a).hom.hom = a x
  rw [retraction_points, groupMap_points]

/-- The étale factor used in the dual kernel argument (`intnorms.tex`, lines 113–126)
splits off as soon as its points are identified with those of the finite group scheme. -/
private theorem exists_split_etale (X Y : Grp (Over (Spec (.of k))))
    [IsFinite X.X.hom] [IsFinite Y.X.hom] [Etale Y.X.hom]
    (e : (Over.mk (𝟙 (Spec (.of k))) ⟶ X.X) ≃* (Over.mk (𝟙 (Spec (.of k))) ⟶ Y.X)) :
    ∃ (u : X ⟶ Y) (v : Y ⟶ X), v ≫ u = 𝟙 Y := by
  obtain ⟨u, hu⟩ := exists_lift_points X Y e.toMonoidHom
  obtain ⟨v, hv⟩ := exists_lift_points Y X e.symm.toMonoidHom
  refine ⟨u, v, ?_⟩
  have h (y : Over.mk (𝟙 (Spec (.of k))) ⟶ Y.X) : y ≫ (v ≫ u).hom.hom = y := by
    rw [Grp.comp_hom_hom, ← Category.assoc, hv, hu]
    exact e.apply_symm_apply y
  have : AlgebraicGeometry.IsReduced Y.X.left := isReduced_smooth_over_field Y.X.hom
  have : LocallyOfFiniteType ((v ≫ u).hom.hom.left ≫ Y.X.hom) := by
    rw [Over.w]
    infer_instance
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply ext_of_apply_eq Y.X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro y _ _
    obtain ⟨x, rfl⟩ := (pointsEquiv Y.X).surjective y
    exact congrArg (pointsEquiv Y.X) (h x)
  · simp only [Over.w]

/-- If the Cartier dual of `G` is étale and its points are isomorphic to those of `H`,
then `G` is a direct factor of the Cartier dual of `H`. This gives the multiplicative
factor for the dual Frobenius argument in the draft (`intnorms.tex`, lines 113–126,
and `splitlocal.tex`, lines 197–199). -/
theorem exists_split_cartier (G H : Grp (Over (Spec (.of k))))
    [IsCommMonObj G.X] [IsFinite G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsCommMonObj H.X] [IsFinite H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    [Etale (cartierDualGroupScheme (Spec (.of k)) G).X.hom]
    (e : (Over.mk (𝟙 (Spec (.of k))) ⟶ H.X) ≃*
      (Over.mk (𝟙 (Spec (.of k))) ⟶ (cartierDualGroupScheme (Spec (.of k)) G).X)) :
    ∃ (j : G ⟶ cartierDualGroupScheme (Spec (.of k)) H)
      (r : cartierDualGroupScheme (Spec (.of k)) H ⟶ G), j ≫ r = 𝟙 G := by
  obtain ⟨u, v, hvu⟩ := exists_split_etale H (cartierDualGroupScheme _ G) e
  let D := cartierDualGroupRepresentation (Spec (.of k)) (cartierDualGroupScheme _ G)
  let E := cartierDualGroupRepresentation (Spec (.of k)) H
  let b := cartierBidualEvaluation (Spec (.of k)) G
  have : IsIso b := cartierBidualEvaluation_isIso_affine (.of k) G
  refine ⟨b ≫ D.dualMap E u, E.dualMap D v ≫ inv b, ?_⟩
  rw [Category.assoc, ← Category.assoc (D.dualMap E u), ← D.dualMap_comp E D u v,
    hvu, D.dualMap_id, Category.id_comp, IsIso.hom_inv_id]

end SectionConjecture.Standard.MultiplicativeTorsion
