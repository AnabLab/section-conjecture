import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Standard.NeronMapping
import SectionConjecture.Standard.GoodReductionDescent.Closure
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# Descent of a good model that has an embedding defined over the smaller field

Let `O' ⊇ O` be discrete valuation rings of the fields `T ⊇ k` with `O' ∩ k = O`, and let `A` be an
abelian variety over `k`.

* `exists_grpObj`: a group structure on `F(X)` lifts to `X`, for a monoidal functor `F` that is
  bijective on the morphisms from powers of `X` to `X`.
* `hasGoodReduction_of_isPullback`: a scheme `X` over `O` with generic fibre `A` whose base change
  to `O'` is a good model of `A_T` is a good model of `A`. The group law of `A` extends to `X` by
  the Néron mapping property, which descends from `O'` to `O` along the faithfully flat map
  `Spec O' → Spec O`.
* `hasGoodReduction_of_embedding`: if a good model `Z` of `A_T` over `O'` has a closed immersion
  into a projective space over `O'` whose restriction to the generic fibre is defined over `k`,
  then `A` has good reduction over `O`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.Standard.GoodReductionDescent

section Group

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] [BraidedCategory C] [BraidedCategory D]

open Functor in
/-- **Lifting a group structure along a functor.** Let `F` be a braided monoidal functor and `X` an
object such that `F` is bijective on the morphisms to `X` from every object in a class `P` that
contains the unit object and `X` and is closed under products. A commutative group structure on
`F(X)` lifts to `X`. -/
theorem exists_grpObj (F : C ⥤ D) [F.Braided] (P : C → Prop) (h1 : P (𝟙_ C))
    (hmul : ∀ Y Z, P Y → P Z → P (Y ⊗ Z)) (X : C) (hX : P X)
    (hF : ∀ Y, P Y → Function.Bijective (F.map (X := Y) (Y := X)))
    {G : D} [GrpObj G] [IsCommMonObj G] (e : F.obj X ≅ G) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom e.hom := by
  let g : GrpObj (F.obj X) := GrpObj.ofIso e.symm
  have he : IsMonHom e.hom := by
    have : IsMonHom e.symm.hom := inferInstance
    exact inferInstanceAs (IsMonHom e.symm.inv)
  have hXX := hmul X X hX hX
  have inj {Y : C} (hY : P Y) {u v : Y ⟶ X} (h : F.map u = F.map v) : u = v := (hF Y hY).1 h
  obtain ⟨one, hone⟩ := (hF _ h1).2 (OplaxMonoidal.η F ≫ η[F.obj X])
  obtain ⟨mul, hmu⟩ := (hF _ hXX).2 (OplaxMonoidal.δ F X X ≫ μ[F.obj X])
  obtain ⟨inv, hinv⟩ := (hF _ hX).2 ι[F.obj X]
  have hone' : LaxMonoidal.ε F ≫ F.map one ≫ e.hom = η[G] := by
    rw [hone, Category.assoc, Functor.Monoidal.ε_η_assoc, IsMonHom.one_hom]
  have hmu' : LaxMonoidal.μ F X X ≫ F.map mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[G] := by
    rw [hmu, Category.assoc, Functor.Monoidal.μ_δ_assoc, IsMonHom.mul_hom]
  have hcomm : (β_ (F.obj X) (F.obj X)).hom ≫ μ[F.obj X] = μ[F.obj X] := by
    rw [← cancel_mono e.hom, Category.assoc, IsMonHom.mul_hom e.hom,
      ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  have hcomm' : (β_ X X).hom ≫ mul = mul := inj hXX (by
    rw [F.map_comp, hmu, Functor.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, hcomm])
  let m : MonObj X :=
    { one := one
      mul := mul
      one_mul := inj (hmul _ _ h1 hX) (by simp [hone, hmu, ← OplaxMonoidal.δ_natural_left_assoc])
      mul_one := inj (hmul _ _ hX h1) (by simp [hone, hmu, ← OplaxMonoidal.δ_natural_right_assoc])
      mul_assoc := inj (hmul _ _ hXX hX) (by
        simp [hmu, ← OplaxMonoidal.δ_natural_left_assoc,
          ← OplaxMonoidal.δ_natural_right_assoc]) }
  let gr : GrpObj X :=
    { inv := inv
      left_inv := inj hX (by
        change F.map (lift inv (𝟙 X) ≫ mul) = F.map (toUnit X ≫ one)
        simp [hone, hmu, hinv, OplaxMonoidal.η_of_cartesianMonoidalCategory])
      right_inv := inj hX (by
        change F.map (lift (𝟙 X) inv ≫ mul) = F.map (toUnit X ≫ one)
        simp [hone, hmu, hinv, OplaxMonoidal.η_of_cartesianMonoidalCategory]) }
  refine ⟨gr, ⟨hcomm'⟩, ⟨?_, ?_⟩⟩
  · rw [Functor.obj.η_def, Category.assoc]
    exact hone'
  · rw [Functor.obj.μ_def, Category.assoc]
    exact hmu'

end Group

variable {k T : Type} [Field k] [Field T] [Algebra k T] {O : ValuationSubring k}
  {O' : ValuationSubring T}

open SmoothProjCurve.GoodModel (comapRingHom spec_map_comp_comapRingHom)

/-- `Spec O' → Spec O` is flat. -/
theorem flat_spec [IsDiscreteValuationRing O] (hO : O'.comap (algebraMap k T) = O) :
    Flat (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO))) := by
  rw [Flat.SpecMap_iff]
  let := (comapRingHom (algebraMap k T) hO).toAlgebra
  have : Module.IsTorsionFree O O' := by
    refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun x y h ↦ ?_
    exact Subtype.ext ((algebraMap k T).injective (congrArg Subtype.val h))
  exact inferInstanceAs (Module.Flat O O')

/-- `O → O'` is a local homomorphism. -/
theorem isLocalHom_comapRingHom (hO : O'.comap (algebraMap k T) = O) :
    IsLocalHom (comapRingHom (algebraMap k T) hO) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have hy' : algebraMap k T x * (y : T) = 1 := congrArg Subtype.val hy
  have hx0 : (x : k) ≠ 0 := fun h ↦ by simp [h] at hy'
  have hinv : (x : k)⁻¹ ∈ O := by
    refine (SetLike.ext_iff.mp hO _).mp ?_
    change algebraMap k T (x : k)⁻¹ ∈ O'
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hy']
    exact y.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- `Spec O' → Spec O` is surjective. -/
theorem surjective_spec [IsDiscreteValuationRing O] (hO : O'.comap (algebraMap k T) = O) :
    Surjective (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO))) := by
  let := (comapRingHom (algebraMap k T) hO).toAlgebra
  have : Module.Flat O O' := (Flat.SpecMap_iff.mp (flat_spec hO))
  have : IsLocalHom (algebraMap O O') := isLocalHom_comapRingHom hO
  have : Module.FaithfullyFlat O O' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩

/-- The image of `Spec k → Spec O` is the zero ideal. -/
theorem mem_opensRange_spec [IsDiscreteValuationRing O]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O k)))]
    (x : PrimeSpectrum O) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap O k))) ↔ x.asIdeal = ⊥ := by
  have h (y : PrimeSpectrum k) :
      (Spec.map (CommRingCat.ofHom (algebraMap O k)) y : PrimeSpectrum O).asIdeal = ⊥ := by
    change y.asIdeal.comap (algebraMap O k) = ⊥
    rw [Ideal.eq_bot_of_prime y.asIdeal]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O k)
  constructor
  · rintro ⟨y, rfl⟩
    exact h y
  · intro hx
    exact ⟨(⊥ : PrimeSpectrum k), PrimeSpectrum.ext ((h _).trans hx.symm)⟩

/-- `Spec T = Spec O' ×_{Spec O} Spec k`: a nonzero nonunit of `O` generates `T` over `O'`. -/
theorem isPullback_spec [IsDiscreteValuationRing O] [IsDiscreteValuationRing O']
    (hO : O'.comap (algebraMap k T) = O) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap O' T)))
      (Spec.map (CommRingCat.ofHom (algebraMap k T)))
      (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO)))
      (Spec.map (CommRingCat.ofHom (algebraMap O k))) := by
  have hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O k))) :=
    OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  have hj' : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O' T))) :=
    OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  refine (IsOpenImmersion.isPullback _ _ _ _
    (spec_map_comp_comapRingHom (algebraMap k T) hO) ?_).flip
  ext x
  change (PrimeSpectrum.comap (comapRingHom (algebraMap k T) hO) x ∈
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap O k)))) ↔
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap O' T)))
  refine (mem_opensRange_spec (O := O) _).trans
    (Iff.trans ?_ (mem_opensRange_spec (O := O') x).symm)
  have := isLocalHom_comapRingHom hO
  constructor
  · intro h
    by_contra hx
    have hmax : x.asIdeal.IsMaximal := x.isPrime.isMaximal hx
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have h1 : π ∈ (PrimeSpectrum.comap (comapRingHom (algebraMap k T) hO) x).asIdeal := by
      change comapRingHom (algebraMap k T) hO π ∈ x.asIdeal
      rw [IsLocalRing.eq_maximalIdeal hmax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        isUnit_map_iff]
      exact hπ.not_isUnit
    rw [h] at h1
    exact hπ.ne_zero h1
  · intro h
    change x.asIdeal.comap (comapRingHom (algebraMap k T) hO) = ⊥
    rw [h]
    refine Ideal.comap_bot_of_injective _ fun x y h ↦ ?_
    exact Subtype.ext ((algebraMap k T).injective (congrArg Subtype.val h))

section Descend

variable [IsDiscreteValuationRing O] [IsDiscreteValuationRing O']
  (hO : O'.comap (algebraMap k T) = O) {A : SAV.AbVar k} (𝒵 : (A.baseChange T).GoodModel O')
  {X : Over (Spec (.of O))} (i : A.sch.left ⟶ X.left) (r : 𝒵.sch.left ⟶ X.left)
  (hr : IsPullback r 𝒵.sch.hom X.hom
    (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO))))

include hr in
/-- **The Néron mapping property descends** from `O'` to `O`. -/
theorem surjective_genericFibre_map [IsSeparated X.hom]
    (e : (genericFibre O).obj X ≅ A.sch) (he : e.hom.left ≫ i = pullback.fst X.hom _)
    (hc : (𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom _) ≫ r =
      pullback.fst A.sch.hom (AV.baseMap k T) ≫ i)
    (Y : Over (Spec (.of O))) [Smooth Y.hom] :
    Function.Surjective ((genericFibre O).map (X := Y) (Y := X)) := by
  intro f
  set b := Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO))
  set j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  set j' := Spec.map (CommRingCat.ofHom (algebraMap O' T))
  have hsq : IsPullback j' (AV.baseMap k T) b j := isPullback_spec hO
  have : Flat b := flat_spec hO
  have : Surjective b := surjective_spec hO
  -- the base change of `Y` to `O'` and its generic fibre
  let Y' : Over (Spec (.of O')) := (Over.pullback b).obj Y
  have : Smooth Y'.hom := inferInstanceAs (Smooth (pullback.snd Y.hom b))
  let c : ((genericFibre O').obj Y').left ⟶ ((genericFibre O).obj Y).left :=
    pullback.lift (pullback.fst Y'.hom j' ≫ pullback.fst Y.hom b)
      (pullback.snd Y'.hom j' ≫ AV.baseMap k T) (by
        rw [Category.assoc, Category.assoc, ← hsq.w, pullback.condition]
        exact pullback.condition_assoc _)
  let f' : (genericFibre O').obj Y' ⟶ (A.baseChange T).sch :=
    Over.homMk (pullback.lift (c ≫ (f ≫ e.hom).left) (pullback.snd Y'.hom j')
      (show (c ≫ (f ≫ e.hom).left) ≫ A.sch.hom = pullback.snd Y'.hom j' ≫ AV.baseMap k T by
        rw [Category.assoc, Over.w (f ≫ e.hom)]
        exact pullback.lift_snd _ _ _)) (pullback.lift_snd _ _ _)
  obtain ⟨h, hh, -⟩ := 𝒵.existsUnique_lift f'
  let D : Over (Spec (.of O)) := Over.mk (pullback.fst Y.hom b ≫ Y.hom)
  let p : D ⟶ Y := Over.homMk (pullback.fst Y.hom b)
  let g : D ⟶ X := Over.homMk (h.left ≫ r) (by
    have h1 : h.left ≫ 𝒵.sch.hom = pullback.snd Y.hom b := Over.w h
    rw [Category.assoc, hr.w, reassoc_of% h1]
    exact pullback.condition.symm)
  have : Flat D.hom := inferInstanceAs (Flat (pullback.fst Y.hom b ≫ Y.hom))
  have : Flat p.left := inferInstanceAs (Flat (pullback.fst Y.hom b))
  have : Surjective p.left := inferInstanceAs (Surjective (pullback.fst Y.hom b))
  have : QuasiCompact p.left := inferInstanceAs (QuasiCompact (pullback.fst Y.hom b))
  refine OAI.AlgebraicGeometry.AbelianScheme.HomExtension.descend_generic_map_from_flat_cover
    p f g ?_
  -- the generic fibre of `D` is that of `Y'`
  have hp : IsPullback (pullback.fst Y'.hom j') (pullback.snd Y'.hom j' ≫ AV.baseMap k T)
      D.hom j := by
    have h2 : D.hom = Y'.hom ≫ b := pullback.condition
    rw [h2]
    exact (IsPullback.of_hasPullback Y'.hom j').paste_vert hsq
  let c' := hp.isoPullback.hom
  have hc'1 : c' ≫ pullback.fst D.hom j = pullback.fst Y'.hom j' := hp.isoPullback_hom_fst
  have hc'2 : c' ≫ pullback.snd D.hom j = pullback.snd Y'.hom j' ≫ AV.baseMap k T :=
    hp.isoPullback_hom_snd
  refine Over.OverMorphism.ext ((cancel_epi c').mp (pullback.hom_ext ?_ ?_))
  · have h1 : c' ≫ ((genericFibre O).map p).left = c := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc]
        refine (congrArg (c' ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
        rw [reassoc_of% hc'1]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc]
        refine (congrArg (c' ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
        rw [hc'2]
        exact (pullback.lift_snd _ _ _).symm
    have h2 : c ≫ f.left ≫ pullback.fst X.hom j = pullback.fst Y'.hom j' ≫ h.left ≫ r := by
      have h3 : c ≫ (f ≫ e.hom).left = f'.left ≫ pullback.fst A.sch.hom (AV.baseMap k T) :=
        (pullback.lift_fst _ _ _).symm
      have h4 : ((genericFibre O').map h).left ≫ 𝒵.generic.hom.left = f'.left :=
        congrArg Over.Hom.left hh
      have h5 : 𝒵.generic.hom.left ≫ 𝒵.generic.inv.left = 𝟙 _ :=
        congrArg Over.Hom.left 𝒵.generic.hom_inv_id
      have h6 : ((genericFibre O').map h).left ≫ pullback.fst 𝒵.sch.hom j' =
          pullback.fst Y'.hom j' ≫ h.left := pullback.lift_fst _ _ _
      calc c ≫ f.left ≫ pullback.fst X.hom j = (c ≫ (f ≫ e.hom).left) ≫ i := by
            rw [← he]
            simp only [Over.comp_left, Category.assoc]
        _ = f'.left ≫ pullback.fst A.sch.hom (AV.baseMap k T) ≫ i :=
            (congrArg (· ≫ i) h3).trans (Category.assoc _ _ _)
        _ = f'.left ≫ (𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom j') ≫ r :=
            congrArg (f'.left ≫ ·) hc.symm
        _ = ((genericFibre O').map h).left ≫ (𝒵.generic.hom.left ≫ 𝒵.generic.inv.left) ≫
              pullback.fst 𝒵.sch.hom j' ≫ r := by
            rw [← h4]
            simp only [Category.assoc]
        _ = pullback.fst Y'.hom j' ≫ h.left ≫ r := by
            rw [h5]
            exact (congrArg (((genericFibre O').map h).left ≫ ·) (Category.id_comp _)).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) h6).trans
                (Category.assoc _ _ _)))
    have h3 : (c' ≫ ((genericFibre O).map g).left) ≫ pullback.fst X.hom j =
        pullback.fst Y'.hom j' ≫ h.left ≫ r := by
      rw [Category.assoc]
      refine (congrArg (c' ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      rw [reassoc_of% hc'1]
      rfl
    refine Eq.trans ?_ h3.symm
    rw [← h2, ← h1]
    simp only [Category.assoc]
    rfl
  · have h1 := Over.w ((genericFibre O).map p ≫ f)
    have h2 := Over.w ((genericFibre O).map g)
    rw [Category.assoc, Category.assoc]
    exact congrArg (c' ≫ ·) (h1.trans h2.symm)

include hr in
/-- A proper scheme `X` over `O` with generic fibre `A` whose base change to `O'` is a good model of
`A_T`, compatibly with the generic fibres, is a good model of `A` for a suitable group law. -/
theorem hasGoodReduction_of_isPullback [IsProper X.hom]
    (hi : IsPullback i A.sch.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap O k))))
    (hc : (𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom _) ≫ r =
      pullback.fst A.sch.hom (AV.baseMap k T) ≫ i) : A.HasGoodReduction O := by
  have : Flat (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO))) := flat_spec hO
  have : Surjective (Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO))) :=
    surjective_spec hO
  have hsm : Smooth X.hom := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hr.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ 𝒵.smooth
  have hgc : GeometricallyConnected X.hom := geometricallyConnected_of_isPullback hr
  let e : (genericFibre O).obj X ≅ A.sch :=
    Over.isoMk hi.isoPullback.symm (by
      exact (Iso.inv_comp_eq _).mpr hi.isoPullback_hom_snd.symm)
  have he : e.hom.left ≫ i = pullback.fst X.hom _ := hi.isoPullback_inv_fst
  have : IsCommMonObj A.sch := inferInstance
  obtain ⟨g, gc, hg⟩ := exists_grpObj (genericFibre O) (fun Y ↦ Smooth Y.hom)
    (inferInstanceAs (Smooth (𝟙 _)))
    (fun Y Z (_ : Smooth Y.hom) (_ : Smooth Z.hom) ↦
      inferInstanceAs (Smooth (pullback.fst Y.hom Z.hom ≫ Y.hom))) X hsm
    (fun Y (_ : Smooth Y.hom) ↦
      ⟨OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective
        (K := k) Y X, surjective_genericFibre_map hO 𝒵 i r hr e he hc Y⟩) e
  exact ⟨{ sch := X, generic := e, isMonHom_generic := hg }⟩

end Descend

/-- **Descent of an embedded good model.** Let `𝒵` be a good model of `A_T` over `O'` with a closed
immersion into `ℙ^I` over `O'` whose restriction to the generic fibre is the base change of a
morphism `g : A → ℙ^I` over `k`. Then `A` has good reduction over `O`: the closure of `A` in
`ℙ^I` over `O` is a good model. -/
theorem hasGoodReduction_of_embedding [IsDiscreteValuationRing O] [IsDiscreteValuationRing O']
    (hO : O'.comap (algebraMap k T) = O) {A : SAV.AbVar k} (𝒵 : (A.baseChange T).GoodModel O')
    {I : Type} [Finite I] (g : A.sch.left ⟶ PSpace I) (g' : 𝒵.sch.left ⟶ PSpace I)
    [IsClosedImmersion (prod.lift 𝒵.sch.hom g')]
    (hg : (𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom _) ≫ g' =
      pullback.fst A.sch.hom (AV.baseMap k T) ≫ g) : A.HasGoodReduction O := by
  set b := Spec.map (CommRingCat.ofHom (comapRingHom (algebraMap k T) hO)) with hb
  set j := Spec.map (CommRingCat.ofHom (algebraMap O k)) with hj
  set j' := Spec.map (CommRingCat.ofHom (algebraMap O' T)) with hj'
  have hsq : IsPullback j' (AV.baseMap k T) b j := isPullback_spec hO
  have : Flat b := flat_spec hO
  have : Surjective b := surjective_spec hO
  have : IsOpenImmersion j :=
    OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  have : IsOpenImmersion j' :=
    OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  let w : pullback A.sch.hom (AV.baseMap k T) ⟶ 𝒵.sch.left :=
    𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom j'
  have hZ : IsPullback w (pullback.snd A.sch.hom (AV.baseMap k T)) 𝒵.sch.hom j' := by
    refine (IsPullback.of_hasPullback 𝒵.sch.hom j').of_iso
      ((Over.forget _).mapIso 𝒵.generic) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · have h5 : 𝒵.generic.hom.left ≫ 𝒵.generic.inv.left = 𝟙 _ :=
        congrArg Over.Hom.left 𝒵.generic.hom_inv_id
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst 𝒵.sch.hom j') h5).trans (Category.id_comp _))).trans
          (Category.comp_id _).symm |>.symm
    · exact (Category.comp_id _).trans (Over.w 𝒵.generic.hom).symm
    · simp
    · simp
  have : IsDominant j' :=
    ⟨j'.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsSchemeTheoreticallyDominant j' := .of_isDominant _
  have : IsSchemeTheoreticallyDominant w := .of_isPullback hZ.flip
  have : (PSpace I).IsSeparated := ⟨inferInstance⟩
  obtain ⟨X, x, y, i, r, h1, h2, h3, h4⟩ := exists_isPullback_of_embedding hsq
    (IsPullback.of_hasPullback A.sch.hom (AV.baseMap k T)) hZ g g' hg
  have : IsProper x := by
    have : IsProper (prod.lift x y ≫ prod.fst) := inferInstance
    rwa [prod.lift_fst] at this
  have : IsProper (Over.mk x).hom := this
  exact hasGoodReduction_of_isPullback (X := Over.mk x) hO 𝒵 i r h3 h2 h4

end SectionConjecture.Standard.GoodReductionDescent
