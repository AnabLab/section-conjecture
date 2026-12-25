import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Curves.Places
import SectionConjecture.PartI.SpecialFibrePoints
import SectionConjecture.Standard.NormalModelComponents
import SectionConjecture.Standard.CurveNormalModelJoin
import SectionConjecture.Standard.NormalModelRealize
import SectionConjecture.Standard.NormalModelExtension

/-!
# A normal model is determined by its component valuations (N5u of the split of S1)

Let `O ⊆ K` be a discrete valuation ring and `X` a smooth projective curve over `K` with function
field `F`. This file proves that two normal models of `X` over `O` with the same set of component
valuations are isomorphic, compatibly with their generic fibres
(`NormalModel.exists_iso_of_isComponentValuation_iff`, J. Rüth, *Models of curves and
valuations*, PhD thesis, Ulm, 2014, Chapter 3, Proposition 3.9), and proves what N5a
(`NormalModel.exists_extend_aut`) needs besides it:

* `NormalModel.IsComponentValuation.eq`: a point of the special fibre is the centre of at most one
  component valuation (the converse of `NormalModel.eq_of_isComponentValuation`);
* `NormalModel.finite_setOf_isComponentValuation`: there are finitely many component valuations,
  from `NormalModel.finite_setOf_isComponentPoint`;
* `NormalModel.twist`: the model `𝒳` with its generic fibre identified with `X` through an
  automorphism `τ⁻¹` of `X`, and `NormalModel.isComponentValuation_twist_iff`, its component
  valuations.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Topology

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

namespace NormalModel

variable (𝒳 : X.NormalModel O)

/-! ### Valuations and points -/

omit [Algebra K F] in
/-- `𝒪_{𝒳,ξ} → v` is bijective, for the map `φ` of `IsComponentValuation`. -/
theorem bijective_stalkClosedPointTo {v : ValuationSubring F} (φ : Spec (.of v) ⟶ 𝒳.sch.left)
    (hφ : IsIso (φ.stalkMap (closedPoint v))) :
    Function.Bijective (Scheme.stalkClosedPointTo φ).hom := by
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- A valuation with the same centre as a component valuation is that component valuation
(Rüth, *Models of curves and valuations*, Chapter 3, Proposition 3.9).
Both valuation rings induce the same embedding of the stalk into the function field. -/
theorem IsComponentValuation.eq_of_center
    {η : SAV.spec K F ⟶ X.toOver} {v w : ValuationSubring F} {ξ : 𝒳.sch.left}
    (hv : 𝒳.IsComponentValuation η v ξ) (l : Spec (.of w) ⟶ 𝒳.sch.left)
    (hl : Spec.map (CommRingCat.ofHom w.subtype) ≫ l = 𝒳.genericPoint η)
    (hlξ : l (closedPoint w) = ξ) : w = v := by
  obtain ⟨-, φ, hφ, hφξ, hφi⟩ := hv
  change Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η at hl
  have h : l (closedPoint w) = φ (closedPoint v) := hlξ.trans hφξ.symm
  let b := Scheme.stalkTo l (specializes_of_eq h)
  have hb : IsLocalHom b.hom := Scheme.isLocalHom_stalkTo l h
  have key (g : v) :
      ∃ t, (Scheme.stalkClosedPointTo φ).hom t = g ∧ ((b.hom t : w) : F) = g := by
    obtain ⟨t, rfl⟩ := (bijective_stalkClosedPointTo 𝒳 φ hφi).2 g
    have e := Scheme.stalkTo_comp_eq_of_comp_eq (hl.trans hφ.symm) (specializes_of_eq h)
      specializes_rfl
    rw [Scheme.stalkTo_rfl] at e
    exact ⟨t, rfl, congrArg (fun g => g.hom t) e⟩
  have hle : v.toSubring ≤ w.toSubring := fun g hg => by
    obtain ⟨t, -, ht⟩ := key ⟨g, hg⟩
    change ((b.hom t : w) : F) = g at ht
    exact ht ▸ (b.hom t).2
  have hdom : v.toLocalSubring ≤ w.toLocalSubring := by
    refine ⟨hle, ⟨fun g hg => ?_⟩⟩
    obtain ⟨t, rfl, ht⟩ := key g
    have hg' : IsUnit (b.hom t) := (Subtype.ext ht : b.hom t = Subring.inclusion hle _) ▸ hg
    exact (isUnit_of_map_unit b.hom t hg').map _
  exact ValuationSubring.toLocalSubring_injective
    ((ValuationSubring.isMax_toLocalSubring v).eq_of_le hdom).symm

/-- **A point is the centre of at most one component valuation**: a valuation ring of `F` that
dominates the valuation ring `𝒪_{𝒳,ξ} = v` is `v`. -/
theorem IsComponentValuation.eq {η : SAV.spec K F ⟶ X.toOver} {v w : ValuationSubring F}
    {ξ : 𝒳.sch.left} (hv : 𝒳.IsComponentValuation η v ξ) (hw : 𝒳.IsComponentValuation η w ξ) :
    w = v := by
  obtain ⟨-, l, hl, hlξ, -⟩ := hw
  exact hv.eq_of_center 𝒳 l hl hlξ

/-- There are finitely many component valuations. -/
theorem finite_setOf_isComponentValuation [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) :
    {v : ValuationSubring F | ∃ ξ, 𝒳.IsComponentValuation η v ξ}.Finite :=
  (𝒳.finite_setOf_isComponentPoint.biUnion fun ξ _ =>
    (show {v | 𝒳.IsComponentValuation η v ξ}.Subsingleton from
      fun _ hv _ hw => hw.eq 𝒳 hv).finite).subset
    fun _ ⟨_, hξ⟩ => Set.mem_biUnion hξ.1 hξ

/-! ### Transport along an automorphism of `F` -/

/-- Let `σ` be an automorphism of `F` and `g : Spec F → Y`. A morphism `Spec v → Y` that extends
`Spec σ ≫ g` gives one from `Spec σ⁻¹(v)` that extends `g`, with the same image of the closed
point and isomorphic stalks. -/
theorem exists_comap_of_extends {Y : Scheme} (σ : F ≃+* F) {g : Spec (.of F) ⟶ Y}
    {v : ValuationSubring F} {ξ : Y}
    (h : ∃ φ : Spec (.of v) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ φ =
      Spec.map (CommRingCat.ofHom (σ : F →+* F)) ≫ g ∧ φ.base (closedPoint v) = ξ ∧
      IsIso (φ.stalkMap (closedPoint v))) :
    ∃ ψ : Spec (.of (v.comap (σ : F →+* F))) ⟶ Y,
      Spec.map (CommRingCat.ofHom (algebraMap (v.comap (σ : F →+* F)) F)) ≫ ψ = g ∧
      ψ.base (closedPoint _) = ξ ∧ IsIso (ψ.stalkMap (closedPoint _)) := by
  obtain ⟨φ, hφ, hφξ, hφi⟩ := h
  let w := v.comap (σ : F →+* F)
  let ρ : v ≃+* w :=
    { toFun := fun y => ⟨σ.symm y, by simp [w, ValuationSubring.mem_comap]⟩
      invFun := fun y => ⟨σ y, y.2⟩
      left_inv := fun y => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun y z => by ext; simp
      map_add' := fun y z => by ext; simp }
  let r : Spec (.of w) ⟶ Spec (.of v) := Spec.map (CommRingCat.ofHom (ρ : v →+* w))
  have : IsIso r := by
    have : IsIso (CommRingCat.ofHom (ρ : v →+* w)) :=
      ⟨CommRingCat.ofHom (ρ.symm : w →+* v), by ext; simp, by ext; simp⟩
    infer_instance
  have hr : r.base (closedPoint w) = closedPoint v := by
    have : IsLocalHom (ρ : v →+* w) :=
      ⟨fun a ha => by simpa using ha.map (ρ.symm : w →+* v)⟩
    exact IsLocalRing.comap_closedPoint (ρ : v →+* w)
  refine ⟨r ≫ φ, ?_, ?_, ?_⟩
  · have e : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ r =
        Spec.map (CommRingCat.ofHom (σ.symm : F →+* F)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap v F)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    rw [← Category.assoc, e, Category.assoc, hφ, ← Category.assoc, ← Spec.map_comp]
    convert Category.id_comp g
    rw [← Spec.map_id]
    congr 1
    ext y
    simp
  · change φ (r (closedPoint w)) = ξ
    rw [hr, hφξ]
  · have key : ∀ y, y = closedPoint v → IsIso (φ.stalkMap y) := by
      rintro y rfl
      exact hφi
    have e := Scheme.Hom.stalkMap_comp r φ (closedPoint w)
    have : IsOpenImmersion r := inferInstance
    have h1 : IsIso (φ.stalkMap (r (closedPoint w))) := key _ hr
    have h2 : ∀ x, IsIso (r.stalkMap x) := fun x => inferInstance
    have : IsIso ((r ≫ φ).stalkMap (closedPoint w)) := by
      rw [e]
      exact IsIso.comp_isIso' h1 (h2 _)
    exact this

/-! ### The twisted model -/

/-- **The model `𝒳` with its generic fibre identified with `X` through `τ⁻¹`**, for an automorphism
`τ` of `X`. -/
def twist (τ : X.toOver ≅ X.toOver) : X.NormalModel O :=
  { 𝒳 with generic := 𝒳.generic ≪≫ τ.symm }

/-- The generic point of the twisted model is that of `𝒳` after `Spec τ_F`. -/
theorem genericPoint_twist (η : SAV.spec K F ⟶ X.toOver) (τ : X.toOver ≅ X.toOver)
    (τF : F ≃ₐ[K] F) (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η) :
    (𝒳.twist τ).genericPoint η =
      Spec.map (CommRingCat.ofHom (τF : F →+* F)) ≫ 𝒳.genericPoint η := by
  have h := congrArg CommaMorphism.left hτ
  simp only [Over.comp_left] at h
  simp only [genericPoint, twist, Iso.trans_inv, Iso.symm_inv, Over.comp_left]
  rw [← Category.assoc, ← Category.assoc, h]
  rfl

/-- **The component valuations of the twisted model** are the `τ_F`-images of those of `𝒳`. -/
theorem isComponentValuation_twist_iff (η : SAV.spec K F ⟶ X.toOver) (τ : X.toOver ≅ X.toOver)
    (τF : F ≃ₐ[K] F) (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η) (v : ValuationSubring F)
    (ξ : 𝒳.sch.left) :
    (𝒳.twist τ).IsComponentValuation η v ξ ↔
      𝒳.IsComponentValuation η (v.comap (τF : F →+* F)) ξ := by
  let σ : F ≃+* F := τF.toRingEquiv
  have hg := 𝒳.genericPoint_twist η τ τF hτ
  constructor
  · rintro ⟨hξ, h⟩
    refine ⟨hξ, ?_⟩
    rw [hg] at h
    exact exists_comap_of_extends σ h
  · rintro ⟨hξ, h⟩
    refine ⟨hξ, ?_⟩
    obtain ⟨φ, h1, h2, h3⟩ := h
    have h' : ∃ φ : Spec (.of (v.comap (σ : F →+* F))) ⟶ 𝒳.sch.left,
        Spec.map (CommRingCat.ofHom (algebraMap _ F)) ≫ φ =
          Spec.map (CommRingCat.ofHom (σ.symm : F →+* F)) ≫
            (Spec.map (CommRingCat.ofHom (σ : F →+* F)) ≫ 𝒳.genericPoint η) ∧
        φ.base (closedPoint _) = ξ ∧ IsIso (φ.stalkMap (closedPoint _)) := by
      refine ⟨φ, h1.trans ?_, h2, h3⟩
      have e : CommRingCat.ofHom (σ : F →+* F) ≫ CommRingCat.ofHom (σ.symm : F →+* F) = 𝟙 _ := by
        ext y
        simp
      rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_id, Category.id_comp]
    have hv : (v.comap (σ : F →+* F)).comap (σ.symm : F →+* F) = v := by
      ext y
      simp [ValuationSubring.mem_comap]
    have := exists_comap_of_extends σ.symm h'
    rw [hv] at this
    rw [hg]
    exact this

/-! ### The morphisms in both directions -/

/-- For the comparison of models in Rüth, *Models of curves and valuations*, Chapter 3,
Proposition 3.9, a valuation centred at a closed point of the first model is also centred at
a closed point of the second, provided all component valuations of the second occur on the first. -/
theorem isClosed_center [IsDiscreteValuationRing O] (𝒳 𝒴 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (h : ∀ v, (∃ ξ, 𝒴.IsComponentValuation η v ξ) → ∃ ζ, 𝒳.IsComponentValuation η v ζ)
    (v : ValuationSubring F) (a : Spec (.of v) ⟶ 𝒳.sch.left) (b : Spec (.of v) ⟶ 𝒴.sch.left)
    (ha : Spec.map (CommRingCat.ofHom v.subtype) ≫ a = 𝒳.genericPoint η)
    (hb : Spec.map (CommRingCat.ofHom v.subtype) ≫ b = 𝒴.genericPoint η)
    (he : a ≫ 𝒳.sch.hom = b ≫ 𝒴.sch.hom)
    (hc : IsClosed ({a (closedPoint v)} : Set 𝒳.sch.left)) :
    IsClosed ({b (closedPoint v)} : Set 𝒴.sch.left) := by
  have hbaseClosed : IsClosed ({𝒳.sch.hom (a (closedPoint v))} : Set (Spec (.of O))) := by
    simpa only [Set.image_singleton] using 𝒳.sch.hom.isClosedMap _ hc
  have haO : 𝒳.sch.hom (a (closedPoint v)) = closedPoint O := by
    exact (Set.mem_singleton_iff.mp ((specializes_closedPoint _).mem_closed hbaseClosed
      (Set.mem_singleton _))).symm
  have hbO : 𝒴.sch.hom (b (closedPoint v)) = closedPoint O := by
    have hh := congrArg (fun f : Spec (.of v) ⟶ Spec (.of O) => f (closedPoint v)) he
    change 𝒳.sch.hom (a (closedPoint v)) = 𝒴.sch.hom (b (closedPoint v)) at hh
    exact hh.symm.trans haO
  by_contra hn
  let ξ := b (closedPoint v)
  have hξ : 𝒴.IsComponentPoint ξ := (𝒴.isComponentPoint_iff_not_isClosed _ hbO).mpr hn
  obtain ⟨w, hw, hξw⟩ := 𝒴.exists_isComponentValuation η hη ξ hξ
  have hvw := hξw.eq_of_center 𝒴 b hb rfl
  subst v
  obtain ⟨ζ, hζ, φ, hφ, hφζ, -⟩ := h w ⟨ξ, hξw⟩
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap w F))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap w F)).mpr
      (((RingHom.injective_iff_ker_eq_bot (algebraMap w F)).mp Subtype.val_injective).trans_le
        bot_le)⟩
  have ea : a = φ := by
    refine ext_of_isDominant_of_isSeparated 𝒳.sch.hom ?_
      (Spec.map (CommRingCat.ofHom (algebraMap w F))) (ha.trans hφ.symm)
    rw [𝒳.comp_hom_eq η hw ha, 𝒳.comp_hom_eq η hw hφ]
  have hclosed : IsClosed ({ζ} : Set 𝒳.sch.left) := by
    simpa only [ea, hφζ] using hc
  exact (𝒳.isComponentPoint_iff_not_isClosed _ hζ.1).mp hζ hclosed

private theorem mono_spec_fraction (O : ValuationSubring K) :
    Mono (Spec.map (CommRingCat.ofHom (algebraMap O K))) := by
  have : Epi (CommRingCat.ofHom (algebraMap O K)) := CommRingCat.epi_iff_epi.mpr inferInstance
  exact Functor.map_mono Scheme.Spec (CommRingCat.ofHom (algebraMap O K)).op

/-- The generic-point map of a normal model is monic if its presentation on the curve is monic. -/
theorem mono_genericPoint (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Mono η.left) : Mono (𝒳.genericPoint η) := by
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap O K))) := mono_spec_fraction O
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  unfold genericPoint
  infer_instance

/-- Maps between two normal models preserving the common generic point are inverse and give an
isomorphism compatible with the markings of the generic fibres (Rüth, Proposition 3.9). -/
theorem exists_iso_of_homs [IsDiscreteValuationRing O] (𝒳 𝒴 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (f : 𝒳.sch ⟶ 𝒴.sch) (g : 𝒴.sch ⟶ 𝒳.sch)
    (hf : 𝒳.genericPoint η ≫ f.left = 𝒴.genericPoint η)
    (hg : 𝒴.genericPoint η ≫ g.left = 𝒳.genericPoint η) :
    ∃ e : 𝒳.sch ≅ 𝒴.sch, (genericFibre O).map e.hom ≫ 𝒴.generic.hom = 𝒳.generic.hom := by
  have comp_id {A B : X.NormalModel O} (a : A.sch ⟶ B.sch) (b : B.sch ⟶ A.sch)
      (ha : A.genericPoint η ≫ a.left = B.genericPoint η)
      (hb : B.genericPoint η ≫ b.left = A.genericPoint η) : a ≫ b = 𝟙 A.sch := by
    have : IsDominant (A.genericPoint η) := A.isDominant_genericPoint η hη.1
    ext1
    apply ext_of_isDominant_of_isSeparated A.sch.hom
      ((Over.w (a ≫ b)).trans (Over.w (𝟙 A.sch)).symm) (A.genericPoint η)
    rw [Over.comp_left, ← Category.assoc, ha, hb, Over.id_left, Category.comp_id]
  refine ⟨⟨f, g, comp_id f g hf hg, comp_id g f hg hf⟩, ?_⟩
  change (genericFibre O).map f ≫ 𝒴.generic.hom = 𝒳.generic.hom
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have := hη.1
  have : Nonempty (SAV.spec K F).left := ⟨closedPoint F⟩
  have : IsDominant η.left := Scheme.Hom.isDominant_of_flat _
  have : IsSeparated ((genericFibre O).obj 𝒴.sch).hom := by
    change IsSeparated (pullback.snd 𝒴.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K))))
    infer_instance
  have he : 𝒳.generic.inv ≫ (genericFibre O).map f = 𝒴.generic.inv := by
    ext1
    apply ext_of_isDominant_of_isSeparated ((genericFibre O).obj 𝒴.sch).hom
      ((Over.w _).trans (Over.w 𝒴.generic.inv).symm) η.left
    have : Mono (Spec.map (CommRingCat.ofHom (algebraMap O K))) := mono_spec_fraction O
    apply (cancel_mono (pullback.fst 𝒴.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K))))).mp
    have hfst : ((genericFibre O).map f).left ≫
        pullback.fst 𝒴.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K))) =
        pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K))) ≫ f.left :=
      pullback.lift_fst _ _ _
    simp only [Over.comp_left, Category.assoc]
    rw [hfst]
    simpa only [genericPoint, Category.assoc] using hf
  rw [← cancel_epi 𝒳.generic.inv, ← Category.assoc, he, Iso.inv_hom_id, Iso.inv_hom_id]

/-- A normal model dominates every normal model whose component valuations
it contains (Rüth, *Models of Curves and Valuations*, Lemma 3.8).
The morphism is characterized by its value on the common generic point. -/
theorem exists_hom_of_isComponentValuation [IsDiscreteValuationRing O]
    (𝒳 𝒴 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (h : ∀ v, (∃ ξ, 𝒴.IsComponentValuation η v ξ) → ∃ ζ, 𝒳.IsComponentValuation η v ζ) :
    ∃ f : 𝒳.sch ⟶ 𝒴.sch, 𝒳.genericPoint η ≫ f.left = 𝒴.genericPoint η := by
  have : IsNoetherian 𝒳.sch.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace 𝒳.sch.hom }
  have := 𝒳.mono_genericPoint η hη.2
  have := 𝒳.flat_genericPoint η hη.1
  have : IsDominant (𝒳.genericPoint η) := 𝒳.isDominant_genericPoint η hη.1
  have e : 𝒳.genericPoint η ≫ 𝒳.sch.hom = 𝒴.genericPoint η ≫ 𝒴.sch.hom := by
    rw [genericPoint_comp_hom, genericPoint_comp_hom]
  obtain ⟨f, hf, he⟩ := SectionExtension.exists_hom_of_closed_stalks
    𝒳.sch.hom 𝒴.sch.hom (𝒳.genericPoint η) (𝒴.genericPoint η)
    (SectionExtension.exists_stalk_of_closed_centers _ _ _ _ e
      (isClosed_center 𝒳 𝒴 η hη h))
  exact ⟨Over.homMk f hf, he⟩

end NormalModel

/-- **Standard result.** (N5u of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, and `𝒳`, `𝒴`
normal models of `X` over `O` with the same valuations of the components of their special fibres.
Then the identity of `X` extends to an isomorphism `𝒳 ≅ 𝒴` over `O`.

Proof in the literature: J. Rüth, *Models of curves and valuations*, PhD thesis, Ulm, 2014,
Chapter 3, Proposition 3.9; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002,
§4.4, Corollary 4.3, and §8.3, Proposition 3.4. Let `𝒵` be the closure of the graph of the
identity of `X` in `𝒳 ×_O 𝒴`; the projections `p : 𝒵 → 𝒳`, `q : 𝒵 → 𝒴` are proper and
birational. If `p` contracted a component `E` of `𝒵_s` to a closed point `x`, then `q` would not
contract `E` (`𝒵 → 𝒳 ×_O 𝒴` is a closed immersion), so `q(E)` is a component of `𝒴_s` with
valuation `w`. The local ring of `𝒵` at the generic point of `E` dominates `w`, hence is `w`, and it
dominates `𝒪_{𝒳,x}`: the centre of `w` on `𝒳` is `x`, not the generic point of a component, against
the hypothesis. So `p` is quasi-finite, hence finite, and finite and birational onto the normal
`𝒳`, hence an isomorphism; likewise `q`.

The proof below studies the graph over each closed-point stalk, then glues the extensions.
The two morphisms are inverse by separatedness. -/
theorem NormalModel.exists_iso_of_isComponentValuation_iff [IsDiscreteValuationRing O]
    (𝒳 𝒴 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F)
    (h : ∀ v, (∃ ξ, 𝒳.IsComponentValuation η v ξ) ↔ ∃ ζ, 𝒴.IsComponentValuation η v ζ) :
    ∃ e : 𝒳.sch ≅ 𝒴.sch, (genericFibre O).map e.hom ≫ 𝒴.generic.hom = 𝒳.generic.hom := by
  -- The given flat monomorphism already identifies the function field.
  obtain ⟨f, hf⟩ := 𝒳.exists_hom_of_isComponentValuation 𝒴 η hη (fun v ↦ (h v).mpr)
  obtain ⟨g, hg⟩ := 𝒴.exists_hom_of_isComponentValuation 𝒳 η hη (fun v ↦ (h v).mp)
  exact 𝒳.exists_iso_of_homs 𝒴 η hη f g hf hg

end SectionConjecture.SmoothProjCurve
