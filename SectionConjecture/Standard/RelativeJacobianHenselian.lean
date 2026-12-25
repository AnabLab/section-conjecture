import SectionConjecture.Standard.ClosedFibreCurve
import SectionConjecture.Standard.RelativeJacobian
import SectionConjecture.Standard.RelativePicGluing

/-!
# The relative Jacobian over a strictly henselian discrete valuation ring

Let `O` be a henselian discrete valuation ring with algebraically closed residue field `κ`, and
`𝒳` a smooth proper model over `O` of a curve `X` with geometrically connected fibres. The
relative `Pic⁰` of `𝒳` is built from its special fibre by
`RelPic.exists_representsZero_of_h1_eq`: the special fibre is the smooth curve
`𝒳.closedCurve`, which is its own normalization. This gives the relative Jacobian of `𝒳`
(`SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian`) without
`RelPic.exists_representsZero`. `hasGoodReduction_of_isAlbanese` only needs it over such a
base: the valuation ring of the inertia field.

`𝒳` is projective over `O` (`SmoothProjCurve.GoodModel.isProjective`), which
`RelPic.exists_representsZero_of_h1_eq` assumes.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

variable {k : Type} [Field k] {O : ValuationSubring k}

/-- **Standard result.** A smooth proper model `𝒳` of a curve over a discrete valuation ring
`O` is projective over `O`. `𝒳` is regular, being smooth over the regular scheme `Spec O`, and
proper and flat over `O` of relative dimension `1`, and a regular proper flat curve over a
discrete valuation ring is projective: Q. Liu, *Algebraic Geometry and Arithmetic Curves*,
Oxford 2002, Theorem 8.3.16 (Lichtenbaum), together with Proposition 8.3.11 for the reduction
to a normal fibred surface.

Searched Mathlib, TauCeti and openai/math: none has projectivity of proper curves over a
discrete valuation ring; openai/math proves `IsProjective` for curves over a field. -/
theorem SmoothProjCurve.GoodModel.isProjective [IsDiscreteValuationRing O]
    {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) : IsProjective 𝒳.sch.hom := by
  sorry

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

/-- **The relative Jacobian over a strictly henselian base.** `exists_relativeJacobian` for a
henselian discrete valuation ring `O` with algebraically closed residue field, with the relative
`Pic⁰` from `exists_representsZero_of_henselian` in place of `RelPic.exists_representsZero`.
Proof: as `exists_relativeJacobian`, from `JacobianExistence.exists_picZero_abelianScheme_of`. -/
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
