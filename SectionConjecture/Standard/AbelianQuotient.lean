import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic

/-! # Quotient of an abelian variety by a finite étale subgroup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

private theorem exists_grpObj_of_points {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A H : C} [GrpObj A] (i : H ⟶ A) [Mono i]
    (hone : ∀ {V : C}, ∃ e : V ⟶ H, e ≫ i = 1)
    (hinv : ∀ {V : C} (x : V ⟶ H), ∃ y : V ⟶ H, y ≫ i = (x ≫ i)⁻¹)
    (hmul : ∀ {V : C} (x y : V ⟶ H), ∃ z : V ⟶ H, z ≫ i = (x ≫ i) * (y ≫ i)) :
    ∃ G : GrpObj H, letI := G; IsMonHom i := by
  obtain ⟨e, he⟩ := hone (V := 𝟙_ C)
  obtain ⟨v, hv⟩ := hinv (𝟙 H)
  obtain ⟨m, hm⟩ := hmul (fst H H) (snd H H)
  have hpoint {T : C} (a : T ⟶ H ⊗ H) :
      a ≫ m ≫ i = (a ≫ fst H H ≫ i) * (a ≫ snd H H ≫ i) := by
    rw [hm, MonObj.comp_mul]
  have hv' : v ≫ i = i⁻¹ := by simpa only [Category.id_comp] using hv
  let G : GrpObj H :=
    { one := e
      mul := m
      inv := v
      one_mul := by
        rw [← cancel_mono i, Category.assoc, hpoint, whiskerRight_fst_assoc,
          whiskerRight_snd_assoc, leftUnitor_hom, he, MonObj.comp_one, one_mul]
      mul_one := by
        rw [← cancel_mono i, Category.assoc, hpoint, whiskerLeft_fst_assoc,
          whiskerLeft_snd_assoc, rightUnitor_hom, he, MonObj.comp_one, mul_one]
      mul_assoc := by
        rw [← cancel_mono i]
        simp only [Category.assoc, hpoint, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
          whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, associator_hom_fst_assoc,
          associator_hom_snd_fst_assoc, associator_hom_snd_snd_assoc, MonObj.comp_mul, mul_assoc]
      left_inv := by
        rw [← cancel_mono i, Category.assoc, hpoint]
        simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp, Category.assoc, he,
          MonObj.comp_one, hv', inv_mul_cancel]
      right_inv := by
        rw [← cancel_mono i, Category.assoc, hpoint]
        simp only [lift_fst_assoc, lift_snd_assoc, Category.id_comp, Category.assoc, he,
          MonObj.comp_one, hv', mul_inv_cancel] }
  refine ⟨G, ⟨?_, ?_⟩⟩
  · change e ≫ i = η[A]
    exact he.trans (MonObj.one_eq_one A).symm
  · change m ≫ i = (i ⊗ₘ i) ≫ μ[A]
    rw [hm, MonObj.mul_eq_mul A, MonObj.comp_mul]
    simp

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
  obtain ⟨G, hG⟩ := exists_grpObj_of_points i hone hinv hmul
  let : GrpObj H := G
  let : IsMonHom i := hG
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
