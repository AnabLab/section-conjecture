import SectionConjecture.Standard.CurveNormalModels
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.SmoothFiber
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Smooth

/-!
# Fibres of a normal model and sections over a strictly henselian base

In the compact-type argument for Lemma 4.1 (S1, #1977), a field-valued point of the
base lies either over the generic point or over the closed point. In the first case
the fibre comes from the original smooth projective curve. In the second case the
smooth locus of the reduced special fibre lifts to an open of the model on which
the closed fibre is smooth. This gives a section by Hensel's lemma.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.SmoothProjCurve.NormalModel

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

/-- A field-valued point of the spectrum of a discrete valuation ring lies over either
the generic point or the closed point. -/
theorem injective_or_ker_eq_maximalIdeal [IsDiscreteValuationRing O]
    {κ : Type} [Field κ] (φ : O →+* κ) :
    Function.Injective φ ∨ RingHom.ker φ = maximalIdeal O := by
  rw [RingHom.injective_iff_ker_eq_bot]
  exact or_iff_not_imp_left.mpr fun h ↦ eq_maximalIdeal ((RingHom.ker_isPrime φ).isMaximal h)

/-- An injective field-valued point of the base of a normal model factors through its
generic fibre. This identifies the fibre with the base-changed curve in step 2 of S1
(Lemma 4.1). -/
def fibreIsoBaseChangeOfInjective (𝒳 : X.NormalModel O) {κ : Type} [Field κ]
    (φ : O →+* κ) (hinj : Function.Injective φ) :
    letI : Algebra K κ := (IsFractionRing.lift (K := K) hinj).toAlgebra
    Over.mk (𝒳.fibre φ).π ≅ X.baseChange κ := by
  let ρ : K →+* κ := IsFractionRing.lift hinj
  let j := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let g := Spec.map (CommRingCat.ofHom ρ)
  have hρ : ρ.comp (algebraMap O K) = φ := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have h : Spec.map (CommRingCat.ofHom φ) = g ≫ j := by
    change Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (algebraMap O K))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ]
  change (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj 𝒳.sch ≅
    (Over.pullback g).obj X.toOver
  exact eqToIso (congrArg (fun u ↦ (Over.pullback u).obj 𝒳.sch) h) ≪≫
      (Over.pullbackComp g j).app 𝒳.sch ≪≫ (Over.pullback g).mapIso 𝒳.generic

/-- The generic branch of the geometric reducedness and connectedness of a normal model
in step 2 of S1 (Lemma 4.1). -/
theorem isReduced_connectedSpace_of_injective (𝒳 : X.NormalModel O) {κ : Type} [Field κ]
    (φ : O →+* κ) (hinj : Function.Injective φ) :
    IsReduced (𝒳.fibre φ).X ∧ ConnectedSpace (𝒳.fibre φ).X := by
  let : Algebra K κ := (IsFractionRing.lift (K := K) hinj).toAlgebra
  let C := X.baseChangeCurve κ
  have : GeometricallyIntegral C.toOver.hom := C.geometricallyIntegral
  let e := (Over.forget (Spec (.of κ))).mapIso (𝒳.fibreIsoBaseChangeOfInjective φ hinj)
  have : IsIntegral ((Over.forget (Spec (.of κ))).obj (X.baseChange κ)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have : IsIntegral (𝒳.fibre φ).X := IsIntegral.of_isIso e.inv
  exact ⟨inferInstance, inferInstance⟩

/-- The generic branch of the fibre dimension calculation for a normal model in step 2
of S1 (Lemma 4.1). -/
theorem topologicalKrullDim_fibre_eq_one_of_injective (𝒳 : X.NormalModel O) {κ : Type} [Field κ]
    (φ : O →+* κ) (hinj : Function.Injective φ) :
    topologicalKrullDim (𝒳.fibre φ).X = 1 := by
  let : Algebra K κ := (IsFractionRing.lift (K := K) hinj).toAlgebra
  let e := (Over.forget _).mapIso (𝒳.fibreIsoBaseChangeOfInjective φ hinj)
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
    (X.baseChangeCurve κ).dim_eq_one

/-- A reduced special fibre has a nonempty smooth locus over the algebraically
closed residue field (Stacks, Tag 056V). Lifting this locus to an open of the
model gives the neighborhood used for the section in step 2 of S1 (#1977). -/
theorem exists_open_smooth_specialFibre [IsDiscreteValuationRing O] [IsAlgClosed (ResidueField O)]
    (𝒳 : X.NormalModel O) (hred : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X) :
    ∃ U : 𝒳.sch.left.Opens, closedPoint O ∈ Set.range (U.ι ≫ 𝒳.sch.hom) ∧
      Smooth (pullback.snd (U.ι ≫ 𝒳.sch.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))) := by
  let r := Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O)))
  let Y := pullback 𝒳.sch.hom r
  let i : Y ⟶ 𝒳.sch.left := pullback.fst 𝒳.sch.hom r
  let π : Y ⟶ Spec (.of (ResidueField O)) := pullback.snd 𝒳.sch.hom r
  have : IsReduced Y := hred
  have : Nonempty Y := by
    obtain ⟨z⟩ := (inferInstance : Nonempty 𝒳.sch.left)
    obtain ⟨x, hx⟩ := (specializes_closedPoint (𝒳.sch.hom z)).mem_closed
      𝒳.sch.hom.isClosedMap.isClosed_range (Set.mem_range_self z)
    obtain ⟨y, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := 𝒳.sch.hom) (g := r)
      x (closedPoint _) (hx.trans (comap_closedPoint (residue O)).symm)
    exact ⟨y⟩
  have : IsClosedImmersion r := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have : LocallyOfFiniteType π := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  obtain ⟨y, hy⟩ := π.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨V, hV, hpre⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp π.smoothLocus.isOpen
  let U : 𝒳.sch.left.Opens := ⟨V, hV⟩
  have hU : i ⁻¹ᵁ U = π.smoothLocus := SetLike.coe_injective hpre
  have hyU : i y ∈ U := by
    change y ∈ i ⁻¹ᵁ U
    rwa [hU]
  refine ⟨U, ?_, ?_⟩
  · refine ⟨⟨i y, hyU⟩, ?_⟩
    change 𝒳.sch.hom (i y) = closedPoint O
    rw [← Scheme.Hom.comp_apply, show i ≫ 𝒳.sch.hom = π ≫ r from pullback.condition,
      Scheme.Hom.comp_apply]
    exact (congrArg r (Subsingleton.elim _ (closedPoint (ResidueField O)))).trans
      (comap_closedPoint (residue O))
  · have hs : Smooth ((i ⁻¹ᵁ U).ι ≫ π) := by
      rw [hU, ← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      simp
    have hpb : IsPullback (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ π) (U.ι ≫ 𝒳.sch.hom) r :=
      ((isPullback_morphismRestrict i U).flip.paste_horiz
        (IsPullback.of_hasPullback 𝒳.sch.hom r).flip).flip
    change Smooth (pullback.snd (U.ι ≫ 𝒳.sch.hom) r)
    rw [← hpb.isoPullback_inv_snd]
    infer_instance

/-- A flat, locally finitely presented scheme over a strictly henselian local ring with
nonempty smooth closed fibre has a section (the lifting step of S1, #1977). -/
theorem exists_section_of_smooth_closedFibre {R : Type} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) [Flat f] [LocallyOfFinitePresentation f]
    (hp : closedPoint R ∈ Set.range f)
    (h : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))))) :
    ∃ s, s ≫ f = 𝟙 _ := by
  have : StrictHenselian R := { toHenselianLocalRing := inferInstance, sepClosed := inferInstance }
  obtain ⟨x, hx⟩ := hp
  let i := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
  have : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := R))
  have hs : f.SmoothAt x := Scheme.Hom.smoothAt_of_closed (IsPullback.of_hasPullback f i) x
    ⟨closedPoint _, (comap_closedPoint (residue R)).trans hx.symm⟩
  obtain ⟨U, hxU, hU⟩ := hs.nhds
  obtain ⟨s, hs⟩ := Hensel.smooth_strict_lift (U.ι ≫ f) (𝟙 _) ⟨⟨x, hxU⟩, hx⟩
  exact ⟨s ≫ U.ι, (Category.assoc _ _ _).trans hs⟩

end SectionConjecture.SmoothProjCurve.NormalModel
