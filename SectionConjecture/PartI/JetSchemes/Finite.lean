import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.ModelMorphism
import SectionConjecture.Standard.PicardDivisible
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
import OAI.AlgebraicGeometry.Stratification.Basic

/-!
# Proper subschemes over a curve

We compare the dimensions of the fibres of a good curve model, then reduce
finiteness for proper subschemes of a scheme affine over the special fibre to
the absence of lifts from finite covers by smooth connected curves (draft §2, Lemma `firstjet`).
-/

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

/-- The field-valued fibres of a good curve model are irreducible, as used for the
special fibre in draft §2, `intnorms.tex` l.259–264. -/
theorem specialFibre_irreducible {k F : Type} [Field k] [Field F] {X : SmoothProjCurve k}
    {O : ValuationSubring k} (M : X.GoodModel O) (f : O →+* F) :
    IrreducibleSpace ↥(pullback M.sch.hom (Spec.map (CommRingCat.ofHom f))) := by
  let s := Spec.map (CommRingCat.ofHom f)
  let π := pullback.snd M.sch.hom s
  let : ConnectedSpace ↥(pullback M.sch.hom s) :=
    GeometricallyConnected.connectedSpace_of_subsingleton π
  let : IsIntegral (pullback M.sch.hom s) := π.isIntegral_of_smooth
  infer_instance

/-- Every field-valued fibre of a good curve model has dimension one, as used in
draft §2, `intnorms.tex` l.305–307. -/
theorem specialFibre_dim {k F : Type} [Field k] [Field F] {X : SmoothProjCurve k}
    {O : ValuationSubring k} (M : X.GoodModel O) (f : O →+* F) :
    topologicalKrullDim ↥(pullback M.sch.hom (Spec.map (CommRingCat.ofHom f))) = 1 := by
  let s := Spec.map (CommRingCat.ofHom f)
  let j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let π := pullback.snd M.sch.hom s
  let πg := pullback.snd M.sch.hom j
  let : ConnectedSpace M.sch.left :=
    GeometricallyConnected.connectedSpace M.sch.hom M.sch.hom.isOpenMap
  let : ConnectedSpace ↥(pullback M.sch.hom s) :=
    GeometricallyConnected.connectedSpace_of_subsingleton π
  let : ConnectedSpace ↥(pullback M.sch.hom j) :=
    GeometricallyConnected.connectedSpace_of_subsingleton πg
  obtain ⟨x⟩ : Nonempty ↥(pullback M.sch.hom s) := inferInstance
  obtain ⟨y⟩ : Nonempty ↥(pullback M.sch.hom j) := inferInstance
  have hrdim : π.rdim x = πg.rdim y := by
    change (pullback.snd M.sch.hom s).rdim x = (pullback.snd M.sch.hom j).rdim y
    rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback M.sch.hom s),
      Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback M.sch.hom j)]
    exact M.sch.hom.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ _
  have hg : topologicalKrullDim ↥(pullback M.sch.hom j) = topologicalKrullDim X.toOver.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso M.generic).hom.homeomorph.isHomeomorph
  rw [← π.rdim_eq_dim x, hrdim, πg.rdim_eq_dim y, hg, X.dim_eq_one]

/-- A finite morphism whose image lies in a proper closed subset of an irreducible
proper curve has source finite over the base field. -/
theorem isFinite_of_not_surjective {k : Type} [Field k] {Z Y : Scheme}
    (f : Z ⟶ Y) [IsFinite f] (g : Y ⟶ Spec (.of k)) [IsProper g]
    [IrreducibleSpace Y] (hd : topologicalKrullDim Y = 1) (h : ¬ Function.Surjective f) :
    IsFinite (f ≫ g) := by
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  let : IsNoetherian Y := ⟨⟩
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have hr : (Set.range f).Finite :=
    (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve hd
      f.isClosedMap.isClosed_range (Set.range_eq_univ.not.mpr h)).1
  let : Finite Z := Set.finite_univ_iff.mp
    ((f.finite_preimage hr).subset (fun x _ => ⟨x, rfl⟩))
  let : LocallyQuasiFinite (f ≫ g) :=
    .of_finite_preimage_singleton _ (fun _ => Set.toFinite _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

open OAI.AlgebraicGeometry.Stratification.Basic in
/-- A finite surjection onto an irreducible scheme restricts to a surjection on
an integral closed subscheme of its source. -/
theorem exists_integral_closedImmersion_of_surjective {Z Y : Scheme} (f : Z ⟶ Y)
    [IsFinite f] [IrreducibleSpace Y] (hf : Function.Surjective f) :
    ∃ (T : Scheme) (j : T ⟶ Z), IsIntegral T ∧ IsClosedImmersion j ∧
      Function.Surjective (j ≫ f) := by
  obtain ⟨z, hz⟩ := hf (genericPoint Y)
  let C : Closeds Z := ⟨closure {z}, isClosed_closure⟩
  let j := reducedClosedSubschemeι C
  have hr : Set.range j = (C : Set Z) := Scheme.IdealSheafData.range_subschemeι _
  let e := j.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  let : IrreducibleSpace (C : Set Z) :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_singleton.closure
  have hT : IsIntegral (reducedClosedSubscheme C) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨e.irreducibleSpace_iff.mpr inferInstance,
      inferInstance⟩
  refine ⟨_, j, hT, inferInstance, ?_⟩
  obtain ⟨t, ht⟩ := hr.ge (subset_closure (Set.mem_singleton z))
  apply Set.range_eq_univ.mp
  refine Set.eq_univ_of_univ_subset ((genericPoint_spec Y).mem_closed_set_iff
    (j ≫ f).isClosedMap.isClosed_range |>.mp ?_)
  exact ⟨t, by rw [Scheme.Hom.comp_apply, ht, hz]⟩

/-- An affine map to an irreducible proper curve has no positive-dimensional
proper closed subscheme of its source if no finite integral cover lifts to the
source (draft §2, `intnorms.tex` l.305–310). -/
theorem isFinite_of_no_integral_lift {k : Type} [Field k] {Z J Y : Scheme}
    (i : Z ⟶ J) [IsClosedImmersion i] (r : J ⟶ Y) [IsAffineHom r]
    (g : Y ⟶ Spec (.of k)) [IsProper g] [IrreducibleSpace Y]
    (hd : topologicalKrullDim Y = 1) [IsProper (i ≫ r ≫ g)]
    (h : ∀ (T : Scheme) [IsIntegral T] (f : T ⟶ Y) [IsFinite f],
      Function.Surjective f → ∀ s : T ⟶ J, s ≫ r ≠ f) :
    IsFinite (i ≫ r ≫ g) := by
  rw [← Category.assoc]
  have : IsProper ((i ≫ r) ≫ g) := by rw [Category.assoc]; infer_instance
  have : IsFinite (i ≫ r) := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp _ g, inferInstance⟩
  apply isFinite_of_not_surjective (i ≫ r) g hd
  intro hsurj
  obtain ⟨T, j, hT, hj, hfj⟩ := exists_integral_closedImmersion_of_surjective (i ≫ r) hsurj
  exact h T (j ≫ i ≫ r) hfj (j ≫ i) (Category.assoc _ _ _)

open OAI.NumericalDimensionOne in
/-- An integral proper curve over an algebraically closed field has a finite surjective
cover by a smooth projective curve, as used in draft §2, `intnorms.tex` l.305–307.
The cover is obtained by taking the smooth model of the function field and extending the
generic map to the proper curve. -/
theorem exists_smooth_finite_cover_of_integral_curve {k : Type} [Field k] [IsAlgClosed k]
    {Y : Scheme} [IsIntegral Y] (sY : Y ⟶ Spec (.of k)) [IsProper sY]
    (hd : topologicalKrullDim Y = 1) :
    ∃ (C : SmoothProjCurve k) (f : C.toOver.left ⟶ Y),
      f ≫ sY = C.toOver.hom ∧ IsFinite f ∧ Surjective f := by
  let : Y.Over (Spec (.of k)) := ⟨sY⟩
  let : LocallyOfFiniteType (Y ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType sY)
  have hF := (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff k (X := Y)).mpr hd
  obtain ⟨C, η, hflat, hmono⟩ := PicardDivisible.exists_smoothProjCurve_of_isAlgClosed hF
  let : IsIntegral C.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  let : SmoothOfRelativeDimension 1 C.toOver.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x ↦ by
      exact_mod_cast (C.toOver.hom.rdim_eq_dim x).trans C.dim_eq_one⟩
  obtain ⟨i, hi⟩ := (Scheme.Hom.flat_mono_iff_generic η.left).mp ⟨hflat, hmono⟩
  let g : Spec C.toOver.left.functionField ⟶ Y :=
    i.inv ≫ Y.fromSpecStalk (genericPoint Y)
  have hg : g ≫ sY = C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ C.toOver.hom := by
    rw [← cancel_epi i.hom]
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hi, Over.w]
    exact Y.fromSpecStalk_genericPoint_comp_over (k := k)
  obtain ⟨f, hf, hfo⟩ :=
    exists_extension_from_functionField_of_smooth_curve C.toOver.hom sY g hg
  let : IsDominant (Y.fromSpecStalk (genericPoint Y)) := dominant_genericPointMap
  let : IsDominant g := inferInstanceAs (IsDominant (i.inv ≫ Y.fromSpecStalk (genericPoint Y)))
  let : IsDominant (C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ f) :=
    hf.symm ▸ inferInstanceAs (IsDominant g)
  let : IsDominant f := IsDominant.of_comp (C.toOver.left.fromSpecStalk (genericPoint C.toOver.left)) f
  let : IsProper (f ≫ sY) := hfo.symm ▸ inferInstanceAs (IsProper C.toOver.hom)
  let : IsProper f := IsProper.of_comp f sY
  let : IsNoetherian C.toOver.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian C.toOver.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace C.toOver.hom }
  let : Nontrivial Y := not_subsingleton_iff_nontrivial.mp fun hs ↦ by
    have hdim : topologicalKrullDim Y ≤ 0 := by
      rw [Scheme.topologicalKrullDim_eq]
      exact Order.krullDim_nonpos_of_subsingleton
    rw [hd] at hdim
    norm_num at hdim
  exact ⟨C, f, hfo, finite_of_proper_dominant_from_smooth_curve C.toOver.hom f, inferInstance⟩

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension.Construction in
/-- It suffices to rule out lifts from smooth connected curves. Take a smooth
model of a dominating component (draft §2, `intnorms.tex` l.305–307). -/
theorem isFinite_of_no_smooth_lift {k : Type} [Field k] [IsAlgClosed k]
    {Z : Scheme} {J Y : Over (Spec (.of k))} [IsProper Y.hom] [IrreducibleSpace Y.left]
    (hd : topologicalKrullDim Y.left = 1) (r : J ⟶ Y) [IsAffineHom r.left]
    (i : Z ⟶ J.left) [IsClosedImmersion i] [IsProper (i ≫ J.hom)]
    (h : ∀ (C : SmoothProjCurve k) (f : C.toOver ⟶ Y) [IsFinite f.left]
      [Surjective f.left] (s : C.toOver ⟶ J), s ≫ r ≠ f) :
    IsFinite (i ≫ J.hom) := by
  have : IsProper (i ≫ r.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  rw [← Over.w r]
  apply isFinite_of_no_integral_lift i r.left Y.hom hd
  intro T _ f _ hf s hs
  have : Surjective f := ⟨hf⟩
  have hdT := (topologicalKrullDim_eq_of_integral_surjective f).trans hd
  obtain ⟨C, j, hj, hjfin, hjsurj⟩ :=
    exists_smooth_finite_cover_of_integral_curve (f ≫ Y.hom) hdT
  let f' : C.toOver ⟶ Y := Over.homMk (j ≫ f) (by rwa [Category.assoc])
  have : IsFinite f'.left := inferInstanceAs (IsFinite (j ≫ f))
  have : Surjective f'.left := inferInstanceAs (Surjective (j ≫ f))
  have hs' : (j ≫ s) ≫ J.hom = C.toOver.hom := by
    rw [← Over.w r, Category.assoc, ← Category.assoc s, hs, hj]
  apply h C f' (Over.homMk (j ≫ s) hs')
  exact Over.OverMorphism.ext (by
    change (j ≫ s) ≫ r.left = j ≫ f
    rw [Category.assoc, hs])

end SectionConjecture.LocalCover
