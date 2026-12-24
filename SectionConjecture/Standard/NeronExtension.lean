import Mathlib.AlgebraicGeometry.Birational.RationalMap
import OAI.AlgebraicGeometry.AbelianScheme.HomExtension
import SectionConjecture.Standard.WeilExtension

/-!
# Extending a morphism from the generic fibre to a proper smooth group scheme

Let `R` be a discrete valuation ring with fraction field `K`, `X` a smooth `R`-scheme and `A` a
proper smooth `R`-group scheme. A morphism `X_K ⟶ A` over `R` extends to `X ⟶ A`
(Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.2, Proposition 8). By the valuative criterion of
properness it extends near every point of codimension one of the special fibre, whose local
ring is a discrete valuation ring. These extensions glue with the given morphism, by
separatedness, to an open subscheme containing every point of codimension at most one. Weil's
extension theorem `Standard.exists_extension_of_coheight_le_one` extends it to all of `X`.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.NeronExtension

universe u

open OAI.AlgebraicGeometry.AbelianScheme
open OAI.AlgebraicGeometry.Foundations.Scheme.LocalDomainComponents

/-- Morphisms on a family of opens that agree on pairwise intersections glue on the union. -/
theorem exists_glue_opens {X Y S : Scheme.{u}} {ι : Type u} (sX : X ⟶ S) (sY : Y ⟶ S)
    (W : ι → X.Opens) (g : ∀ i, (W i).toScheme ⟶ Y) (hg : ∀ i, g i ≫ sY = (W i).ι ≫ sX)
    (h : ∀ i j, X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i) ≫ g i =
      X.homOfLE inf_le_right ≫ g j) :
    ∃ G : (⨆ i, W i).toScheme ⟶ Y, G ≫ sY = (⨆ i, W i).ι ≫ sX ∧
      ∀ i, X.homOfLE (le_iSup W i) ≫ G = g i := by
  let 𝒰 : (⨆ i, W i).toScheme.OpenCover :=
    { I₀ := ι
      X i := (W i).toScheme
      f i := X.homOfLE (le_iSup W i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
        exact ⟨i, ⟨x.1, hi⟩, Subtype.ext (by simp)⟩ }
  have hglue (i j : ι) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    refine (cancel_epi
      (isPullback_opens_inf_le (le_iSup W i) (le_iSup W j)).isoPullback.hom).mp ?_
    simp only [𝒰, IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact h i j
  refine ⟨𝒰.glueMorphisms g hglue, 𝒰.hom_ext _ _ fun i ↦ ?_,
    fun i ↦ 𝒰.ι_glueMorphisms g hglue i⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms g hglue i, hg, ← Category.assoc]
  exact congrArg (· ≫ sX) (X.homOfLE_ι (le_iSup W i)).symm

/-- The inclusion `W ⊓ V ⟶ W` is dominant when `V` is dense. -/
theorem isDominant_homOfLE_inf {X : Scheme.{u}} {V : X.Opens} (hV : Dense (V : Set X))
    (W : X.Opens) : IsDominant (X.homOfLE (inf_le_left : W ⊓ V ≤ W)) := by
  have h : Dense ((X.homOfLE (inf_le_left : W ⊓ V ≤ W)).opensRange : Set W) := by
    rw [Scheme.opensRange_homOfLE]
    exact (hV.preimage W.ι.isOpenMap).mono fun p hp ↦ ⟨p.2, hp⟩
  rw [Scheme.Hom.coe_opensRange] at h
  exact ⟨h⟩

/-- Two morphisms on opens that agree with a morphism on a dense open agree on the
intersection of their domains. -/
theorem homOfLE_comp_eq_of_agree {X Y S : Scheme.{u}} [IsReduced X] (sX : X ⟶ S)
    (sY : Y ⟶ S) [IsSeparated sY] {V : X.Opens} (hV : Dense (V : Set X))
    (f : V.toScheme ⟶ Y) {W₁ W₂ : X.Opens} (g₁ : W₁.toScheme ⟶ Y) (g₂ : W₂.toScheme ⟶ Y)
    (hg₁ : g₁ ≫ sY = W₁.ι ≫ sX) (hg₂ : g₂ ≫ sY = W₂.ι ≫ sX)
    (h₁ : X.homOfLE (inf_le_left : W₁ ⊓ V ≤ W₁) ≫ g₁ = X.homOfLE inf_le_right ≫ f)
    (h₂ : X.homOfLE (inf_le_left : W₂ ⊓ V ≤ W₂) ≫ g₂ = X.homOfLE inf_le_right ≫ f) :
    X.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ≫ g₁ = X.homOfLE inf_le_right ≫ g₂ := by
  have := isDominant_homOfLE_inf hV (W₁ ⊓ W₂)
  refine ext_of_isDominant_of_isSeparated sY ?_
    (X.homOfLE (inf_le_left : W₁ ⊓ W₂ ⊓ V ≤ W₁ ⊓ W₂)) ?_
  · simp only [Category.assoc, hg₁, hg₂, Scheme.homOfLE_ι_assoc]
  · have l₁ : W₁ ⊓ W₂ ⊓ V ≤ W₁ ⊓ V := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have l₂ : W₁ ⊓ W₂ ⊓ V ≤ W₂ ⊓ V := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    calc X.homOfLE (inf_le_left : W₁ ⊓ W₂ ⊓ V ≤ W₁ ⊓ W₂) ≫ X.homOfLE inf_le_left ≫ g₁
        = X.homOfLE l₁ ≫ X.homOfLE (inf_le_left : W₁ ⊓ V ≤ W₁) ≫ g₁ := by
          simp only [Scheme.homOfLE_homOfLE_assoc]
      _ = X.homOfLE l₂ ≫ X.homOfLE (inf_le_left : W₂ ⊓ V ≤ W₂) ≫ g₂ := by
          rw [h₁, h₂]
          simp only [Scheme.homOfLE_homOfLE_assoc]
      _ = X.homOfLE (inf_le_left : W₁ ⊓ W₂ ⊓ V ≤ W₁ ⊓ W₂) ≫ X.homOfLE inf_le_right ≫ g₂ := by
          simp only [Scheme.homOfLE_homOfLE_assoc]

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- On an integral noetherian scheme `Y` smooth over `R`, a morphism to a proper `R`-scheme
`A`, defined on an open `V'` containing the generic point, extends over an open neighbourhood of
a point `y` of codimension one, by the valuative criterion of properness at the local ring of `y`,
a discrete valuation ring. The extension agrees with the given morphism on the overlap. -/
theorem exists_extension_near_codim_one {Y A : Scheme.{u}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian Y] (sY : Y ⟶ Spec (.of R)) [Smooth sY]
    (sA : A ⟶ Spec (.of R)) [IsProper sA] (V' : Y.Opens) (hηV' : genericPoint Y ∈ V')
    (f' : V'.toScheme ⟶ A) (hf' : f' ≫ sA = V'.ι ≫ sY) (y : Y)
    (hy : Order.coheight y = 1) :
    ∃ U : Y.Opens, y ∈ U ∧ ∃ g : U.toScheme ⟶ A, g ≫ sA = U.ι ≫ sY ∧
      Y.homOfLE (inf_le_left : V' ⊓ U ≤ V') ≫ f' = Y.homOfLE inf_le_right ≫ g := by
  have : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
    HomExtensionLocalRings.LocalRings.smooth_stalk_isDiscreteValuationRing sY y hy
  let φ : Spec Y.functionField ⟶ A := V'.fromSpecStalkOfMem (genericPoint Y) hηV' ≫ f'
  have hφ : φ ≫ sA = Y.fromSpecStalk (genericPoint Y) ≫ sY := by
    simp only [φ, Category.assoc, hf', Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  obtain ⟨U, hyU, g, hg, hgφ⟩ :=
    HomExtension.proper_map_extends_near_valuation_stalk sY sA y φ hφ
  have hηU : genericPoint Y ∈ U := (genericPoint_specializes y).mem_open U.isOpen hyU
  have hgη : U.fromSpecStalkOfMem (genericPoint Y) hηU ≫ g = φ := by
    rw [← hgφ, ← Category.assoc]
    congr 1
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y)).symm
  let _ : Y.Over (Spec (.of R)) := ⟨sY⟩
  let _ : A.Over (Spec (.of R)) := ⟨sA⟩
  let p₁ : Y.PartialMap A := ⟨V', V'.isOpen.dense ⟨_, hηV'⟩, f'⟩
  let p₂ : Y.PartialMap A := ⟨U, U.isOpen.dense ⟨_, hηU⟩, g⟩
  have : p₁.IsOver (Spec (.of R)) := ⟨hf'⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨hg⟩
  have : IsSeparated (A ↘ Spec (.of R)) := inferInstanceAs (IsSeparated sA)
  have hequiv : p₁.equiv p₂ := Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq
    (x := genericPoint Y) p₁ p₂ hηV' hηU hgη.symm
  have h := (Scheme.PartialMap.equiv_iff_of_isSeparated (S := Spec (.of R))).mp hequiv
  simp only [Scheme.PartialMap.restrict_hom, p₁, p₂] at h
  exact ⟨U, hyU, g, hg, h⟩

/-- A morphism on an open `U` of an open subscheme `Y` of `X`, agreeing with `f₀ : V ⟶ A` on
`U ∩ V`, is a morphism on the image of `U` in `X` with the same property. -/
theorem exists_image_extension {X Y A S : Scheme.{u}} (sX : X ⟶ S) (sA : A ⟶ S) (i : Y ⟶ X)
    [IsOpenImmersion i] (V : X.Opens) (f₀ : V.toScheme ⟶ A) (U : Y.Opens)
    (g : U.toScheme ⟶ A) (hg : g ≫ sA = U.ι ≫ i ≫ sX)
    (hagree : Y.homOfLE (inf_le_left : i ⁻¹ᵁ V ⊓ U ≤ i ⁻¹ᵁ V) ≫ i.resLE V _ le_rfl ≫ f₀ =
      Y.homOfLE inf_le_right ≫ g) :
    ∃ g' : (i ''ᵁ U).toScheme ⟶ A, g' ≫ sA = (i ''ᵁ U).ι ≫ sX ∧
      X.homOfLE (inf_le_left : i ''ᵁ U ⊓ V ≤ i ''ᵁ U) ≫ g' = X.homOfLE inf_le_right ≫ f₀ := by
  refine ⟨(i.isoImage U).inv ≫ g, ?_, ?_⟩
  · rw [Category.assoc, hg, Iso.inv_comp_eq, ← Category.assoc (i.isoImage U).hom,
      Scheme.Hom.isoImage_hom_ι, Category.assoc]
  · have hrange : Set.range (i ''ᵁ U ⊓ V).ι ⊆ Set.range ((i ⁻¹ᵁ V ⊓ U).ι ≫ i) := by
      rintro _ ⟨⟨z, ⟨u, hu, rfl⟩, hzV⟩, rfl⟩
      exact ⟨⟨u, hzV, hu⟩, rfl⟩
    let c := IsOpenImmersion.lift ((i ⁻¹ᵁ V ⊓ U).ι ≫ i) (i ''ᵁ U ⊓ V).ι hrange
    have hc : c ≫ (i ⁻¹ᵁ V ⊓ U).ι ≫ i = (i ''ᵁ U ⊓ V).ι := IsOpenImmersion.lift_fac _ _ _
    have h₁ : X.homOfLE (inf_le_left : i ''ᵁ U ⊓ V ≤ i ''ᵁ U) ≫ (i.isoImage U).inv =
        c ≫ Y.homOfLE (inf_le_right : i ⁻¹ᵁ V ⊓ U ≤ U) := by
      rw [← cancel_mono (U.ι ≫ i), Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, hc,
        ← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
    have h₂ : X.homOfLE (inf_le_right : i ''ᵁ U ⊓ V ≤ V) =
        c ≫ Y.homOfLE (inf_le_left : i ⁻¹ᵁ V ⊓ U ≤ i ⁻¹ᵁ V) ≫ i.resLE V _ le_rfl := by
      rw [← cancel_mono V.ι, Scheme.homOfLE_ι, Category.assoc, Category.assoc,
        Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc, hc]
    rw [reassoc_of% h₁, h₂, Category.assoc, Category.assoc, hagree]

/-- Let `Y` be an integral noetherian open piece of a smooth `R`-scheme `X`, and `A` proper
over `R`. A morphism to `A` on the generic fibre `V` of `X` extends over an open neighbourhood
of every point of `Y` of codimension at most one that lies on the special fibre. -/
theorem exists_extension_near_point {X A : Scheme.{u}} (sX : X ⟶ Spec (.of R))
    (sA : A ⟶ Spec (.of R)) [IsProper sA] (V : X.Opens)
    (hV : (V : Set X) =
      Set.range (pullback.fst sX (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
    (f₀ : V.toScheme ⟶ A) (hf₀ : f₀ ≫ sA = V.ι ≫ sX) {Y : Scheme.{u}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian Y] (i : Y ⟶ X) [IsOpenImmersion i] [Smooth (i ≫ sX)]
    (y : Y) (hy : Order.coheight (i y) ≤ 1) (hyV : i y ∉ V) :
    ∃ W : X.Opens, i y ∈ W ∧ ∃ g : W.toScheme ⟶ A, g ≫ sA = W.ι ≫ sX ∧
      X.homOfLE (inf_le_left : W ⊓ V ≤ W) ≫ g = X.homOfLE inf_le_right ≫ f₀ := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  -- The generic point of `Y` lies on the generic fibre.
  have hηV : i (genericPoint Y) ∈ V := by
    have : Flat (Over.mk (i ≫ sX)).hom := inferInstanceAs (Flat (i ≫ sX))
    have : IsIntegral (Over.mk (i ≫ sX)).left := inferInstanceAs (IsIntegral Y)
    obtain ⟨l, hl⟩ :=
      HomExtension.generic_point_lifts_to_generic_fiber (K := K) (Over.mk (i ≫ sX))
    let e := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let l' : Spec Y.functionField ⟶ pullback (i ≫ sX) e := l
    have hl' : l' ≫ pullback.fst (i ≫ sX) e = Y.fromSpecStalk (genericPoint Y) := hl
    let q : pullback (i ≫ sX) e ⟶ pullback sX e := pullback.lift (pullback.fst (i ≫ sX) e ≫ i)
      (pullback.snd (i ≫ sX) e) (by rw [Category.assoc]; exact pullback.condition)
    have hq : q ≫ pullback.fst sX e = pullback.fst (i ≫ sX) e ≫ i := pullback.lift_fst _ _ _
    have hlq : (l' ≫ q) ≫ pullback.fst sX e = Y.fromSpecStalk (genericPoint Y) ≫ i := by
      rw [Category.assoc, hq, ← Category.assoc, hl']
    change i (genericPoint Y) ∈ (V : Set X)
    rw [hV]
    refine ⟨q (l' (IsLocalRing.closedPoint Y.functionField)), ?_⟩
    have h := congrArg
      (fun f : Spec Y.functionField ⟶ X ↦ f (IsLocalRing.closedPoint Y.functionField)) hlq
    exact h.trans (congrArg i Scheme.fromSpecStalk_closedPoint)
  have hηV' : genericPoint Y ∈ i ⁻¹ᵁ V := hηV
  -- The point `y` has codimension one in `Y`.
  have hy1 : Order.coheight y = 1 := by
    rw [coheight_eq_of_isOpenImmersion] at hy
    refine le_antisymm hy (Order.one_le_iff_ne_zero.2 fun h0 ↦ hyV ?_)
    have hle : genericPoint Y ≤ y := Order.coheight_eq_zero.mp h0 (le_top : y ≤ ⊤)
    exact (hle : y ⤳ genericPoint Y).mem_open (i ⁻¹ᵁ V).isOpen hηV'
  obtain ⟨U, hyU, g, hg, hagree⟩ := exists_extension_near_codim_one (i ≫ sX) sA (i ⁻¹ᵁ V)
    hηV' (i.resLE V _ le_rfl ≫ f₀)
    (by rw [Category.assoc, hf₀, Scheme.Hom.resLE_comp_ι_assoc]) y hy1
  obtain ⟨g', hg', hag'⟩ := exists_image_extension sX sA i V f₀ U g hg hagree
  exact ⟨i ''ᵁ U, ⟨y, hyU, rfl⟩, g', hg', hag'⟩

/-- Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.2, Proposition 8: an `R`-morphism from the
generic fibre of a smooth `R`-scheme `X` to a proper smooth `R`-group scheme `A` extends to an
`R`-morphism `X ⟶ A`. -/
theorem exists_extension_of_genericFibre (X A : Over (Spec (.of R))) [Smooth X.hom] [GrpObj A]
    [IsProper A.hom] [Smooth A.hom] (e : Spec (.of K) ⟶ Spec (.of R))
    (he : e = Spec.map (CommRingCat.ofHom (algebraMap R K))) [IsOpenImmersion e]
    (f₀ : pullback X.hom e ⟶ A.left) (hf₀ : f₀ ≫ A.hom = pullback.fst X.hom e ≫ X.hom) :
    ∃ F : X ⟶ A, pullback.fst X.hom e ≫ F.left = f₀ := by
  have : IsDominant e := by
    subst he
    exact HomExtension.fraction_field_inclusion_dominant
  have : IsSchemeTheoreticallyDominant e := IsSchemeTheoreticallyDominant.of_isDominant e
  let j := pullback.fst X.hom e
  let V := j.opensRange
  let f₁ : V.toScheme ⟶ A.left := j.isoOpensRange.inv ≫ f₀
  have hf₁ : f₁ ≫ A.hom = V.ι ≫ X.hom := by
    simp only [f₁, V, j, Category.assoc, hf₀]
    rw [Iso.inv_comp_eq, ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
  have hVd : Dense (V : Set X.left) := by
    rw [Scheme.Hom.coe_opensRange]
    exact j.denseRange
  have : IsReduced X.left :=
    isReduced_of_stalkDomains fun x ↦
      (HomExtensionLocalRings.LocalRings.smooth_stalk_properties X.hom x).1
  -- Extensions near the points of codimension one of the special fibre.
  have hloc (x : X.left) (hx : Order.coheight x ≤ 1) (hxV : x ∉ V) :
      ∃ W : X.left.Opens, x ∈ W ∧ ∃ g : W.toScheme ⟶ A.left, g ≫ A.hom = W.ι ≫ X.hom ∧
        X.left.homOfLE (inf_le_left : W ⊓ V ≤ W) ≫ g = X.left.homOfLE inf_le_right ≫ f₁ := by
    obtain ⟨_, ⟨W₀ : X.left.Opens, hW₀, rfl⟩, hxW₀, -⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have : IsAffine W₀ := hW₀
    have : IsLocallyNoetherian W₀ :=
      LocallyOfFiniteType.isLocallyNoetherian (W₀.ι ≫ X.hom)
    have : AlgebraicGeometry.IsNoetherian W₀ := {}
    have hdom (z : W₀.toScheme) : IsDomain (W₀.toScheme.presheaf.stalk z) :=
      (HomExtensionLocalRings.LocalRings.smooth_stalk_properties (W₀.ι ≫ X.hom) z).1
    let x₀ : W₀.toScheme := ⟨x, hxW₀⟩
    have hC := isOpen_irreducibleComponent_of_stalkDomains (X := W₀.toScheme) hdom
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (irreducibleComponent_mem_irreducibleComponents x₀)
    let C : W₀.toScheme.Opens := ⟨irreducibleComponent x₀, hC⟩
    have : IsReduced W₀.toScheme := isReduced_of_stalkDomains hdom
    have : IrreducibleSpace C.toScheme :=
      isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
    have : IsIntegral C.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have : IsLocallyNoetherian C.toScheme :=
      LocallyOfFiniteType.isLocallyNoetherian ((C.ι ≫ W₀.ι) ≫ X.hom)
    have : TopologicalSpace.NoetherianSpace C.toScheme :=
      C.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : CompactSpace C.toScheme := TopologicalSpace.NoetherianSpace.compactSpace _
    have : AlgebraicGeometry.IsNoetherian C.toScheme := {}
    exact exists_extension_near_point (K := K) X.hom A.hom V
      (by subst he; exact Scheme.Hom.coe_opensRange _) f₁ hf₁ (C.ι ≫ W₀.ι)
      ⟨x₀, mem_irreducibleComponent⟩ hx hxV
  choose Wp hxWp gp hgp hagp using hloc
  -- Glue them with `f₁` on the generic fibre.
  let W : Option {x : X.left // Order.coheight x ≤ 1 ∧ x ∉ V} → X.left.Opens :=
    fun o ↦ o.elim V fun x ↦ Wp x.1 x.2.1 x.2.2
  let g : ∀ o, (W o).toScheme ⟶ A.left := fun o ↦
    Option.rec (motive := fun o ↦ (W o).toScheme ⟶ A.left) f₁ (fun x ↦ gp x.1 x.2.1 x.2.2) o
  have hg (o) : g o ≫ A.hom = (W o).ι ≫ X.hom := by
    rcases o with _ | ⟨x, hx, hxV⟩
    · exact hf₁
    · exact hgp x hx hxV
  have hag (o) : X.left.homOfLE (inf_le_left : W o ⊓ V ≤ W o) ≫ g o =
      X.left.homOfLE inf_le_right ≫ f₁ := by
    rcases o with _ | ⟨x, hx, hxV⟩
    · rfl
    · exact hagp x hx hxV
  obtain ⟨G, hG, hGW⟩ := exists_glue_opens X.hom A.hom W g hg fun a b ↦
    homOfLE_comp_eq_of_agree X.hom A.hom hVd f₁ (g a) (g b) (hg a) (hg b) (hag a) (hag b)
  have hU (z : X.left) (hz : Order.coheight z ≤ 1) : z ∈ ⨆ o, W o := by
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hzV : z ∈ V
    · exact ⟨none, hzV⟩
    · exact ⟨some ⟨z, hz, hzV⟩, hxWp z hz hzV⟩
  -- Weil's extension theorem.
  obtain ⟨F, hF⟩ := Standard.exists_extension_of_coheight_le_one X A _ hU G hG
  have hV : V.ι ≫ F.left = f₁ := by
    have h := hGW none
    rw [← hF, Scheme.homOfLE_ι_assoc] at h
    exact h
  refine ⟨F, ?_⟩
  calc pullback.fst X.hom e ≫ F.left = j.isoOpensRange.hom ≫ V.ι ≫ F.left := by
        rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    _ = f₀ := by
        rw [hV]
        exact Iso.hom_inv_id_assoc _ _

end SectionConjecture.NeronExtension
