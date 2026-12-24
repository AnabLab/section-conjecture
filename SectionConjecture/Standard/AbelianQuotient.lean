import OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic

/-! # Quotient of an abelian variety by a finite étale subgroup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

open OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianQuotient.Construction (AbelianScheme)
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme.Construction
  (exists_abelian_scheme_quotient)
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality.Construction
  (proper_smooth_geometricallyIntegral_of_geometricallyConnected)

/-- The quotient by a finite étale closed subgroup of an abelian variety is an abelian variety.
The projection is finite, flat, and surjective, has the prescribed kernel on all test schemes,
and is universal for morphisms invariant under translation by the subgroup. -/
theorem exists_abelianVariety_quotient {k : Type} [Field k]
    (A : AbelianVariety k) {H : Over (Spec (.of k))} [IsFinite H.hom] [Etale H.hom]
    (i : H ⟶ A.toOver) [Mono i] (hi : IsClosedImmersion i.left)
    (hone : ∀ {V : Over (Spec (.of k))}, ∃ e : V ⟶ H, e ≫ i = 1)
    (hinv : ∀ {V : Over (Spec (.of k))} (x : V ⟶ H), ∃ y : V ⟶ H, y ≫ i = (x ≫ i)⁻¹)
    (hmul : ∀ {V : Over (Spec (.of k))} (x y : V ⟶ H),
      ∃ z : V ⟶ H, z ≫ i = (x ≫ i) * (y ≫ i)) :
    ∃ (B : AbelianVariety k) (q : A ⟶ B),
      let f := AbelianVariety.Hom.toOverHom q
      IsFinite f.left ∧ Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ Surjective f.left ∧
        (∀ (T : Over (Spec (.of k))) (a : T ⟶ A.toOver), a ≫ f = 1 ↔ ∃! h : T ⟶ H, h ≫ i = a) ∧
        (∀ (T : Over (Spec (.of k))) (x : A.toOver ⟶ T),
          (∀ (U : Over (Spec (.of k))) (a : U ⟶ A.toOver) (h : U ⟶ H),
            ((h ≫ i) * a) ≫ x = a ≫ x) →
          ∃! g : B.toOver ⟶ T, f ≫ g = x) := by
  obtain ⟨e, he⟩ := hone (V := 𝟙_ _)
  obtain ⟨v, hv⟩ := hinv (𝟙 H)
  obtain ⟨m, hm⟩ := hmul (fst H H) (snd H H)
  have hv' : v ≫ i = i⁻¹ := by simpa only [Category.id_comp] using hv
  let : GrpObj H := groupOfMono i e m v he hm hv'
  have : IsMonHom i := groupOfMono_isMonHom i e m v he hm hv'
  let A' : AbelianScheme (Spec (.of k)) :=
    { toOver := A.toOver
      group := A.grpObj
      commutative := A.isCommMonObj
      proper := A.isProper
      smooth := A.smooth
      connected := A.geometricallyConnected }
  obtain ⟨B', f, hf, ⟨hfin, hflat, hfp⟩, hsurj, hker, hu⟩ :=
    exists_abelian_scheme_quotient _ A' H i hi ⟨inferInstance, inferInstance, inferInstance⟩
  let B : AbelianVariety k :=
    { toOver := B'.toOver
      grpObj := B'.group
      isProper := B'.proper
      geometricallyIntegral :=
        proper_smooth_geometricallyIntegral_of_geometricallyConnected B'.toOver.hom }
  let f' : A.toOver ⟶ B.toOver := f
  have : IsMonHom f' := hf
  let q := AbelianVariety.Hom.mk' f' (IsMonHom.one_hom f') (IsMonHom.mul_hom f')
  refine ⟨B, q, ?_⟩
  change IsFinite (AbelianVariety.Hom.toOverHom q).left ∧ _
  rw [AbelianVariety.Hom.toOverHom_mk' f' (IsMonHom.one_hom f') (IsMonHom.mul_hom f')]
  exact ⟨hfin, hflat, hfp, hsurj, hker, hu⟩

end SectionConjecture.Standard
