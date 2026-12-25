import SectionConjecture.Standard.PicardAbelMap
import SectionConjecture.Standard.RelativePicZero

/-!
# The Albanese of a pointed curve has dimension at most the genus

In draft Lemma 7.1 (`lem:separate`, layerfinite.tex l.33–35), the differences of points
on the image curve generate an abelian variety. The pointed Albanese of the normalization
provides the source of the homomorphism onto that variety.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory MonoidalCategory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.AlgebraicGeometry.FunctionFieldBSD
open TauCeti.AlgebraicGeometry JacobianExistence

/-- For draft Lemma 7.1 (`lem:separate`), a smooth proper curve with a rational point
has a pointed Albanese of dimension at most the genus of its function field. In every
characteristic the abelian part of `Pic⁰` injects on tangent spaces into `Pic⁰`, whose
tangent space at zero is `H¹(X, 𝒪_X)`. -/
theorem exists_isAlbanese_dim_le_genus {k K' : Type} [Field k] [Field K'] [Algebra k K']
    (hK' : IsCurveFunctionField k K') (X : SmoothProjCurve k) (η : SAV.spec k K' ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) :
    ∃ (J : AbelianVariety k) (a : X.toOver ⟶ J.toOver), AbelianVariety.IsAlbanese x a ∧
      topologicalKrullDim J.toOver.left ≤ (genus k K' : WithBot ℕ∞) := by
  let y : PicCore.star k ⟶ X.toSFT := ⟨x.left, Over.w x⟩
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : SmoothOfRelativeDimension 1 X.toSFT.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨X.smooth, fun z ↦ by
      exact_mod_cast (X.toOver.hom.rdim_eq_dim z).trans X.dim_eq_one⟩
  have : ConnectedSpace (X.toSFT.π.fiber (IsLocalRing.closedPoint k)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : IsProjective X.toSFT.π := PeriodRelations.Proper.Curve.projective _ y.hom y.over
  have : Smooth X.toSFT.π := X.smooth
  obtain ⟨E, P, hproj, hconn, r⟩ := PicCore.Picard.exists_rep X.toSFT y
  have : IsProper E.alg.π := hproj.isProper
  obtain ⟨C, i, hi⟩ := exists_abPart E
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hi.ab
  obtain ⟨b, hb, hfac⟩ := pointed_albanese r hi q
  have ha : AGp.IsAlbanese y J b := ⟨q.right, hb, fun {A} ↦ hfac A⟩
  refine ⟨asTC q.right, PicCore.toOver b, isAlbanese_asTC ha, ?_⟩
  have : IsClosedImmersion i.alg.hom := hi.closed
  have hE : E.dim = genus k K' :=
    (PicCore.Tangent.h r).trans ((JacobianGenus.h_eq_finrank_cohomology X.toSFT.X k
      X.toSFT.π 1).trans (JacobianGenus.finrank_cohomology_one_eq_genus hK' X η hη))
  change topologicalKrullDim J.alg.X ≤ _
  rw [q.right.toGood.topologicalKrullDim, DualTheory.dim q, ← hE]
  exact_mod_cast dim_le_dim_of_isClosedImmersion i

end SectionConjecture.Standard
