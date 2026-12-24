import SectionConjecture.Foundations.Jacobian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import OAI.AlgebraicGeometry.PELModuli.IntegralModel.Finite.EtaleSmoothAlgebraDescent
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeFiniteness
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeSmooth

/-! # Geometry of finite étale surjective images of smooth proper curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.PELModuli.IntegralModel.Finite.EtaleSmoothAlgebraDescent

namespace SectionConjecture

private theorem isSeparated_of_proper_comp {X Y S : Scheme} (q : X ⟶ Y) (g : Y ⟶ S)
    [IsFinite q] [Surjective q] [IsProper (q ≫ g)] : IsSeparated g := by
  let r := (pullbackRightPullbackFstIso g (q ≫ g) q).inv ≫ pullback.snd _ _
  let s := (pullbackLeftPullbackSndIso g g q).inv ≫ pullback.fst _ _
  have : IsFinite r := inferInstanceAs (IsFinite (_ ≫ _))
  have : IsFinite s := inferInstanceAs (IsFinite (_ ≫ _))
  have hr₁ : r ≫ pullback.fst g (q ≫ g) = pullback.fst (q ≫ g) (q ≫ g) ≫ q := by
    simpa only [r, Category.assoc] using pullbackRightPullbackFstIso_inv_snd_fst g (q ≫ g) q
  have hr₂ : r ≫ pullback.snd g (q ≫ g) = pullback.snd (q ≫ g) (q ≫ g) := by
    simpa only [r, Category.assoc] using pullbackRightPullbackFstIso_inv_snd_snd g (q ≫ g) q
  have hs₁ : s ≫ pullback.fst g g = pullback.fst g (q ≫ g) := by
    simpa only [s, Category.assoc] using pullbackLeftPullbackSndIso_inv_fst g g q
  have hs₂ : s ≫ pullback.snd g g = pullback.snd g (q ≫ g) ≫ q := by
    simpa only [s, Category.assoc] using pullbackLeftPullbackSndIso_inv_fst_snd g g q
  have hrₛ₁ : (r ≫ s) ≫ pullback.fst g g = pullback.fst (q ≫ g) (q ≫ g) ≫ q := by
    rw [Category.assoc, hs₁, hr₁]
  have hrₛ₂ : (r ≫ s) ≫ pullback.snd g g = pullback.snd (q ≫ g) (q ≫ g) ≫ q := by
    rw [Category.assoc, hs₂, ← Category.assoc, hr₂]
  have h : q ≫ pullback.diagonal g = pullback.diagonal (q ≫ g) ≫ (r ≫ s) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.assoc, hrₛ₁, pullback.diagonal_fst_assoc]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.assoc, hrₛ₂, pullback.diagonal_snd_assoc]
  have : UniversallyClosed (q ≫ pullback.diagonal g) := by
    rw [h]
    infer_instance
  have : UniversallyClosed (pullback.diagonal g) := UniversallyClosed.of_comp_surjective q _
  exact ⟨.of_isPreimmersion _ (pullback.diagonal g).isClosedMap.isClosed_range⟩

private theorem dim_eq_of_finite_flat_surjective {X Y : Scheme} (q : X ⟶ Y)
    [IsFinite q] [Flat q] [Surjective q] : topologicalKrullDim X = topologicalKrullDim Y := by
  let U := Y.affineCover
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover (U.pullback₁ q),
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover U]
  refine iSup_congr fun (i : U.I₀) ↦ ?_
  let q' := U.pullbackHom q i
  have : IsFinite q' := inferInstanceAs <| IsFinite (pullback.snd q (U.f i))
  have : IsAffine (U.X i) := Scheme.isAffine_affineCover Y i
  have : IsAffine ((U.pullback₁ q).X i) := isAffine_of_isAffineHom q'
  have : Flat q' := inferInstanceAs <| Flat (pullback.snd q (U.f i))
  have : Surjective q' := inferInstanceAs <| Surjective (pullback.snd q (U.f i))
  let := q'.appTop.hom.toAlgebra
  have : Module.Finite Γ(U.X i, ⊤) Γ((U.pullback₁ q).X i, ⊤) := q'.finite_appTop
  have : Module.FaithfullyFlat Γ(U.X i, ⊤) Γ((U.pullback₁ q).X i, ⊤) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q').mp
      ⟨inferInstance, inferInstance⟩
  rw [((U.pullback₁ q).X i).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    (U.X i).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum Γ((U.pullback₁ q).X i, ⊤)) =
    topologicalKrullDim (PrimeSpectrum Γ(U.X i, ⊤))
  simp only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul

private theorem geometric_integral_of_finite_flat_surjective {X Y S : Scheme}
    (q : X ⟶ Y) (g : Y ⟶ S) [IsFinite q] [Flat q] [Surjective q]
    [GeometricallyIntegral (q ≫ g)] : GeometricallyIntegral g := by
  constructor
  intro k _ h Z p₁ p₂ hp
  have : IsIntegral (pullback q p₁) :=
    GeometricallyIntegral.geometrically_isIntegral h (pullback.fst q p₁)
      (pullback.snd q p₁ ≫ p₂) ((IsPullback.of_hasPullback q p₁).paste_vert hp)
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · exact (pullback.snd q p₁).surjective.irreducibleSpace (pullback.snd q p₁).continuous
  · open OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeSmooth.Construction in
    exact SchemeSmoothReduced.reduced_of_finite_flat_surjective (pullback.snd q p₁)

/-- A finite étale surjective image of a smooth proper geometrically integral curve is
a smooth proper geometrically integral curve. -/
def SmoothProjCurve.ofFiniteEtale {k : Type} [Field k] (X : SmoothProjCurve k)
    (Q : Over (Spec (.of k))) (π : X.toOver ⟶ Q) [IsFinite π.left] [Etale π.left]
    [Surjective π.left] : SmoothProjCurve k := by
  let q := π.left
  have hq : q ≫ Q.hom = X.toOver.hom := π.w
  have : IsProper (q ≫ Q.hom) := hq ▸ X.proper
  have : LocallyOfFinitePresentation (q ≫ Q.hom) := hq ▸ inferInstanceAs
    (LocallyOfFinitePresentation X.toOver.hom)
  have : GeometricallyIntegral (q ≫ Q.hom) := hq ▸ X.geometricallyIntegral
  have : LocallyOfFinitePresentation Q.hom := by
    open OAI.AlgebraicGeometry.Quotients.FiniteDescent.SchemeFiniteness.Construction in
    exact SchemeFinitenessDescent.locallyOfFinitePresentation q Q.hom
  have : IsSeparated Q.hom := isSeparated_of_proper_comp q Q.hom
  have : UniversallyClosed Q.hom := UniversallyClosed.of_comp_surjective q Q.hom
  have : IsProper Q.hom := ⟨⟩
  have : GeometricallyIntegral Q.hom := geometric_integral_of_finite_flat_surjective q Q.hom
  have hdim : topologicalKrullDim Q.left = 1 :=
    (dim_eq_of_finite_flat_surjective q).symm.trans X.dim_eq_one
  have : Smooth (q ≫ Q.hom) := hq ▸ X.smooth
  have : Smooth Q.hom := smooth_of_finite_etale_cover q Q.hom
  exact ⟨Q, hdim⟩

end SectionConjecture
