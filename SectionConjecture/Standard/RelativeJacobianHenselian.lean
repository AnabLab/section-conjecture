import SectionConjecture.Standard.ClosedFibreCurve
import SectionConjecture.Standard.GoodReductionDescent.Ample
import SectionConjecture.Standard.RelativePicGluing
import SectionConjecture.Standard.RelativePicZero
import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Cartier
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Ample
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# The relative Jacobian over a strictly henselian discrete valuation ring

Let `O` be a henselian discrete valuation ring with algebraically closed residue field `κ`, and
`𝒳` a smooth proper model over `O` of a curve `X` with geometrically connected fibres. The
relative `Pic⁰` of `𝒳` is built from its special fibre by
`RelPic.exists_representsZero_of_h1_eq`: the special fibre is the smooth curve
`𝒳.closedCurve`, which is its own normalization. This gives the relative Jacobian of `𝒳`
(`SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian`). The good reduction argument
applies this over the valuation ring of the inertia field.

`𝒳` is projective over `O` (`SmoothProjCurve.GoodModel.isProjective`), which
`RelPic.exists_representsZero_of_h1_eq` assumes.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

variable {k : Type} [Field k] {O : ValuationSubring k}

section Projectivity

open Standard.GoodReductionDescent
open IsLocalRing (closedPoint)
open OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings
open PeriodRelations.CycleClass

/-- A closed point of the generic curve has codimension one in the model. -/
private theorem exists_horizontal_point [IsDiscreteValuationRing O] {X : SmoothProjCurve k}
    (𝒳 : X.GoodModel O) :
    ∃ p : 𝒳.sch.left, 𝒳.sch.hom p ≠ closedPoint O ∧ Order.coheight p = 1 := by
  have := QuasiCompact.compactSpace_of_compactSpace X.toOver.hom
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X.toOver.left)).exists_closed_singleton
    Set.univ_nonempty
  let j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  have : IsOpenImmersion j := isOpenImmersion_specMap
  have : IsIso 𝒳.generic.inv.left := (Over.forget _).map_isIso 𝒳.generic.inv
  let i := 𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom j
  refine ⟨i x, (mem_range_specMap _).mp ?_, ?_⟩
  · refine ⟨pullback.snd 𝒳.sch.hom j (𝒳.generic.inv.left x), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]
    rfl
  · rw [coheight_eq_of_isOpenImmersion i, ← WithBot.coe_eq_coe,
      ← ringKrullDim_stalk_eq_coheight,
      ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed X.toOver.hom hx, X.dim_eq_one]
    rfl

/-- A horizontal prime divisor meets the special fibre of a good model in a finite set. -/
private theorem finite_horizontal_intersection [IsDiscreteValuationRing O]
    {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) {p : 𝒳.sch.left}
    (hp : 𝒳.sch.hom p ≠ closedPoint O) (hc : Order.coheight p = 1) :
    {x | 𝒳.sch.hom x = closedPoint O ∧ x ∈ closure {p}}.Finite := by
  let f := 𝒳.sch.hom
  let b : Spec (.of O) := closedPoint O
  let i := f.fiberι b
  let K := IsLocalRing.ResidueField ((Spec (.of O)).presheaf.stalk b)
  let g : f.fiber b ⟶ Spec (.of K) := f.fiberToSpecResidueField b
  have : ConnectedSpace 𝒳.sch.left := GeometricallyConnected.connectedSpace f f.isOpenMap
  have := isIntegral_of_smooth_dvr f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian 𝒳.sch.left := {}
  obtain ⟨q, hq, hd⟩ := LocalRings.exists_codimension_one_in_special_fiber f
  have hq' : q ∉ closure {p} := by
    intro h
    have hle : q ≤ p := specializes_iff_mem_closure.mpr h
    have hlt : q < p := lt_of_le_not_ge hle fun hge ↦
      hp ((congrArg f (Specializes.antisymm hle hge).eq).trans hq)
    have := Order.coheight_add_one_le hlt
    rw [hc, hd] at this
    exact absurd this (by decide)
  have : SmoothOfRelativeDimension 1 f :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨𝒳.smooth, 𝒳.rdim_eq_one⟩
  have : SmoothOfRelativeDimension 1 g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback f _) ‹SmoothOfRelativeDimension 1 f›
  have : Smooth g := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    ‹SmoothOfRelativeDimension 1 g›).1
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback f _) 𝒳.proper
  have : ConnectedSpace (f.fiber b) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have := g.isIntegral_of_smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have := QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian (f.fiber b) := {}
  have hr : Set.range i = f ⁻¹' {b} := f.range_fiberι b
  have hfin : (i ⁻¹' closure {p}).Finite := by
    refine Mu.CurveGeom.finite (Mu.CurveGeom.dim_one g).le
      (isClosed_closure.preimage i.continuous) ?_
    obtain ⟨y, rfl⟩ : q ∈ Set.range i := hr.symm ▸ hq
    exact fun e ↦ hq' (show y ∈ i ⁻¹' closure {p} from e.symm ▸ Set.mem_univ y)
  apply (hfin.image i).subset
  rintro x ⟨hx, hx'⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range i := hr.symm ▸ hx
  exact ⟨y, hx', rfl⟩

/-- A smooth proper model of a curve over a discrete valuation ring is projective. The closure
of a closed point of the generic curve is an effective Cartier divisor by regularity. It meets
the special fibre by properness, in finitely many points by dimension. Its associated line
bundle is therefore ample by `PeriodRelations.Proper.Curve.ample_section`. -/
theorem SmoothProjCurve.GoodModel.isProjective [IsDiscreteValuationRing O]
    {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) : IsProjective 𝒳.sch.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
  have : SmoothOfRelativeDimension 1 𝒳.sch.hom :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨𝒳.smooth, 𝒳.rdim_eq_one⟩
  obtain ⟨p, hp, hc⟩ := exists_horizontal_point 𝒳
  obtain ⟨L, e, he, heq⟩ :=
    (Fld.cartier (isRegularLocalRing_stalk 𝒳.sch.hom) p hc).exists_line
  have hz : ∀ x, ¬IsUnit (e x) ↔ x ∈ closure {p} := by
    intro x
    change _ ↔ x ∈ (TopologicalSpace.Closeds.closure {p} : Set 𝒳.sch.left)
    rw [← support_pointIdeal, SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_stalk_ne_top,
      heq, Ne, Ideal.span_singleton_eq_top]
  have : ConnectedSpace (𝒳.sch.hom.fiber (closedPoint O)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  apply LineBundle.IsAmple.isProjective (L := L)
  apply PeriodRelations.Proper.Curve.ample_section 𝒳.sch.hom he
  · have h := (IsLocalRing.specializes_closedPoint (𝒳.sch.hom p)).mem_closed
      (𝒳.sch.hom.isClosedMap _ (isClosed_closure (s := {p})))
      (Set.mem_image_of_mem _ (subset_closure (Set.mem_singleton p)))
    obtain ⟨x, hx, hx'⟩ := h
    exact ⟨x, hx', (hz x).mpr hx⟩
  · simp only [hz]
    exact finite_horizontal_intersection 𝒳 hp hc

end Projectivity

/-- **The relative `Pic⁰` of a smooth proper model over a strictly henselian base.** Let `O` be
a henselian discrete valuation ring with algebraically closed residue field, `𝒳` a smooth proper
model of a curve over `O` with geometrically connected fibres, and `s` a section. Then the
relative `Pic⁰` of `𝒳` is represented by an abelian scheme over `O`.

Proof: `RelPic.exists_representsZero_of_h1_eq`, with the special fibre `𝒳.closedCurve` as the
only component of its normalization. `𝒳` is projective (`isProjective`), flat and geometrically
reduced, being smooth with geometrically connected fibres. Then `RepresentsZero.isProper`,
`RepresentsZero.smooth` and `RepresentsZero.geometricallyConnected`. -/
theorem SmoothProjCurve.GoodModel.exists_representsZero_of_henselian [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (IsLocalRing.ResidueField O)] {X : SmoothProjCurve k}
    (𝒳 : X.GoodModel O)
    (s : SFT.base _ ⟶ ({ X := 𝒳.sch.left, π := 𝒳.sch.hom, sft := {} } : SFT (Spec (.of O)))) :
    ∃ (𝒥 : AGp (Spec (.of O)))
      (P : RelPic.Lines ({ X := 𝒳.sch.left, π := 𝒳.sch.hom, sft := {} } : SFT (Spec (.of O)))
        (RelPic.over 𝒥.alg)),
      RelPic.RepresentsZero _ s 𝒥 P ∧ IsProper 𝒥.alg.π ∧ Smooth 𝒥.alg.π ∧
        GeometricallyConnected 𝒥.alg.π := by
  let 𝒳S : SFT (Spec (.of O)) := { X := 𝒳.sch.left, π := 𝒳.sch.hom, sft := {} }
  have : Smooth 𝒳S.π := 𝒳.smooth
  have : IsProper 𝒳S.π := 𝒳.proper
  have : IsProjective 𝒳S.π := 𝒳.isProjective
  have cg : GeometricallyConnected 𝒳S.π := 𝒳.geometricallyConnected
  have : GeometricallyReduced 𝒳S.π := by
    constructor
    intro K _ t W i q sq
    have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) sq ‹Smooth 𝒳S.π›
    have : ConnectedSpace W := cg.1 _ _ _ sq
    have := q.isIntegral_of_smooth
    infer_instance
  have : Smooth (RelPic.genericFibre 𝒳S).π := inferInstanceAs (Smooth (pullback.snd _ _))
  have hd : topologicalKrullDim (RelPic.specialFibre 𝒳S).X = 1 := 𝒳.closedCurve.dim_eq_one
  have hν : ReducedCurve.IsNormalization (C := fun _ : Unit ↦ 𝒳.closedCurve)
      (X := RelPic.specialFibre 𝒳S) (fun _ ↦ 𝟙 _) := by
    refine ⟨fun _ ↦ ?_, fun x ↦ ⟨(), x, rfl⟩, ⟨⊤, dense_univ, fun _ ↦ ?_, fun _ _ _ _ _ _ ↦ rfl⟩⟩
    · exact inferInstanceAs (IsFinite (𝟙 _))
    · exact inferInstanceAs (IsOpenImmersion ((𝟙 _) ∣_ ⊤))
  obtain ⟨𝒥, P, r⟩ := RelPic.exists_representsZero_of_h1_eq 𝒳S hd s
    (C := fun _ : Unit ↦ 𝒳.closedCurve) (fun _ ↦ 𝟙 _) hν
    (by simp only [Finset.univ_unique, Finset.sum_singleton]; rfl)
  have hd' : ∀ z, 𝒳S.π.rdim z = 1 := 𝒳.rdim_eq_one
  exact ⟨𝒥, P, r, r.isProper hd', r.smooth (RelPic.topologicalKrullDim_fiber_le_one 𝒳S hd'),
    r.geometricallyConnected⟩

/-- **The relative Jacobian over a henselian DVR with algebraically closed residue field.**
Extend the rational point `x` to a section. The abelian scheme representing `Pic⁰` rigidified
along this section (`exists_representsZero_of_henselian`) carries an Abel map
(`JacobianExistence.exists_picZero_abelianScheme_of`). On the generic and special fibres,
translating the map to send any rational point `x₀` to zero gives an Albanese map based at
`x₀` (`JacobianExistence.exists_isAlbanese_fibre`).

See Milne, *Jacobian Varieties*, §§6 and 8, and Bosch, Lütkebohmert and Raynaud,
*Néron Models*, §9.4, Proposition 4. -/
theorem SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (IsLocalRing.ResidueField O)]
    {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) :
    ∃ (𝒥𝒳 : Over (Spec (.of O))) (_ : GrpObj 𝒥𝒳) (_ : IsCommMonObj 𝒥𝒳) (_ : IsProper 𝒥𝒳.hom)
      (_ : Smooth 𝒥𝒳.hom) (_ : GeometricallyConnected 𝒥𝒳.hom) (a : 𝒳.sch ⟶ 𝒥𝒳)
      (P : AbelianVariety k) (i : (genericFibre O).obj 𝒥𝒳 ≅ P.toOver)
      (P₀ : AbelianVariety (IsLocalRing.ResidueField O))
      (i₀ : (Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap O (IsLocalRing.ResidueField O))))).obj 𝒥𝒳 ≅ P₀.toOver),
      (∀ x₀ : 𝟙_ _ ⟶ (genericFibre O).obj 𝒳.sch,
        AbelianVariety.IsAlbanese x₀ (((genericFibre O).map a ≫ i.hom) /
          (toUnit _ ≫ x₀ ≫ (genericFibre O).map a ≫ i.hom))) ∧
      ∀ x₀ : 𝟙_ _ ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom
          (algebraMap O (IsLocalRing.ResidueField O))))).obj 𝒳.sch,
        AbelianVariety.IsAlbanese x₀
          (((Over.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap O (IsLocalRing.ResidueField O))))).map a ≫ i₀.hom) /
          (toUnit _ ≫ x₀ ≫ (Over.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap O (IsLocalRing.ResidueField O))))).map a ≫ i₀.hom)) := by
  let 𝒳S : SFT (Spec (.of O)) := { X := 𝒳.sch.left, π := 𝒳.sch.hom, sft := {} }
  have : Smooth 𝒳S.π := 𝒳.smooth
  have : IsProper 𝒳S.π := 𝒳.proper
  have : GeometricallyConnected 𝒳S.π := 𝒳.geometricallyConnected
  obtain ⟨l, hl⟩ := 𝒳.exists_section x
  obtain ⟨𝒥, a, hp, hs, hc, H⟩ := JacobianExistence.exists_picZero_abelianScheme_of 𝒳S
    𝒳.rdim_eq_one ⟨l, hl⟩ (𝒳.exists_representsZero_of_henselian ⟨l, hl⟩)
  obtain ⟨P, i, hP⟩ := JacobianExistence.exists_isAlbanese_fibre 𝒳S 𝒳.rdim_eq_one ⟨l, hl⟩ 𝒥 a
    (algebraMap O k) (H k (algebraMap O k))
  obtain ⟨P₀, i₀, hP₀⟩ := JacobianExistence.exists_isAlbanese_fibre 𝒳S 𝒳.rdim_eq_one ⟨l, hl⟩
    𝒥 a (algebraMap O (IsLocalRing.ResidueField O))
    (H _ (algebraMap O (IsLocalRing.ResidueField O)))
  exact ⟨𝒥.over, inferInstance, inferInstance, hp, hs, hc, Over.homMk a.hom a.over, P, i, P₀, i₀,
    hP, hP₀⟩

end SectionConjecture
