import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import OAI.NumberTheory.PiExponent.Geometry.CurveMorphismFinite
import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Standard.HenselianExtension
import SectionConjecture.Standard.NormalModelComponents

/-!
# Unique specialization of horizontal points over a henselian DVR

Away from the generic point of the model, points of the generic fibre are closed
on the curve. Use the integral extension of the valuation ring in the residue field
and properness to describe their closures on the model.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

variable [IsDiscreteValuationRing O]

private theorem generic_range_of_ne_closedPoint (p : Spec (.of O)) (hp : p ≠ closedPoint O) :
    p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap O K))) := by
  refine ⟨(⊥ : PrimeSpectrum K), PrimeSpectrum.ext ?_⟩
  have he : p.asIdeal = ⊥ := by
    by_contra hn
    exact hp (PrimeSpectrum.ext (eq_maximalIdeal (p.isPrime.isMaximal_of_ne_bot hn)))
  change (Ideal.comap (algebraMap O K) (⊥ : Ideal K)) = p.asIdeal
  rw [he, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]

private theorem generic_curve_point (𝒳 : X.NormalModel O) (y : 𝒳.sch.left)
    (hy : 𝒳.sch.hom.base y ≠ closedPoint O) :
    ∃ (i : X.toOver.left ⟶ 𝒳.sch.left), IsOpenImmersion i ∧
      i ≫ 𝒳.sch.hom = X.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap O K)) ∧
      ∃ z, i z = y := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap O K))
  have : IsOpenImmersion j :=
    OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings.LocalRings.fraction_inclusion_isOpenImmersion
  have h : y ∈ Set.range (pullback.fst 𝒳.sch.hom j) := by
    rw [Scheme.Pullback.range_fst]
    exact generic_range_of_ne_closedPoint _ hy
  obtain ⟨t, ht⟩ := h
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have hw : 𝒳.generic.inv.left ≫ pullback.snd 𝒳.sch.hom j = X.toOver.hom := 𝒳.generic.inv.w
  refine ⟨𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom j, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hw]
  · have hs : Function.Surjective 𝒳.generic.inv.left :=
      𝒳.generic.inv.left.homeomorph.surjective
    obtain ⟨z, hz⟩ := hs t
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, ht]⟩

/-- A non-generic point over the generic point of the trait has residue field
algebraic over the fraction field, with the given map of the base. -/
theorem NormalModel.exists_generic_residue_algebra (𝒳 : X.NormalModel O)
    (y : 𝒳.sch.left) (hy : 𝒳.sch.hom.base y ≠ closedPoint O)
    (hne : y ≠ _root_.genericPoint 𝒳.sch.left) :
    ∃ a : K →+* 𝒳.sch.left.residueField y,
      𝒳.sch.left.fromSpecResidueField y ≫ 𝒳.sch.hom =
        Spec.map (CommRingCat.ofHom (a.comp (algebraMap O K))) ∧
      (letI := a.toAlgebra; Algebra.IsAlgebraic K (𝒳.sch.left.residueField y)) := by
  obtain ⟨i, hi, hw, z, rfl⟩ := generic_curve_point 𝒳 y hy
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsDominant i := i.isDominant_of_flat
  have hz : z ≠ _root_.genericPoint X.toOver.left := by
    rintro rfl
    exact hne i.apply_genericPoint
  have hc := OAI.PiExponent.CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint _
    X.dim_eq_one.le z hz
  have : IsClosedImmersion (X.toOver.left.fromSpecResidueField z) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  let u := Spec.map (inv (i.residueFieldMap z)) ≫ X.toOver.left.fromSpecResidueField z
  have hu : u ≫ i = 𝒳.sch.left.fromSpecResidueField (i z) := by
    dsimp only [u]
    rw [Category.assoc, ← i.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  let a := Spec.preimage (u ≫ X.toOver.hom)
  refine ⟨a.hom, ?_, ?_⟩
  · rw [← hu, Category.assoc, hw, ← Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap O K) ≫ a)
    rw [Spec.map_comp, show Spec.map a = _ from Spec.map_preimage (u ≫ X.toOver.hom)]
  · have : IsFinite (u ≫ X.toOver.hom) := by
      rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
      unfold u
      infer_instance
    have ha : a.hom.IsIntegral := by
      rw [← IsIntegralHom.SpecMap_iff, show Spec.map a = _ from Spec.map_preimage (u ≫ X.toOver.hom)]
      infer_instance
    let := a.hom.toAlgebra
    exact ⟨fun x ↦ IsIntegral.isAlgebraic (R := K) (x := x) (ha x)⟩

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory IsLocalRing FundamentalInequality

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

private theorem unique_specialization_of_algebraic
    [IsDiscreteValuationRing O] [HenselianLocalRing O] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of O)) [IsProper f] {y x z : Y}
    [Algebra K (Y.residueField y)] [Algebra.IsAlgebraic K (Y.residueField y)]
    (hy : Y.fromSpecResidueField y ≫ f =
      Spec.map (CommRingCat.ofHom ((algebraMap K (Y.residueField y)).comp (algebraMap O K))))
    (hx : y ⤳ x) (hxy : x ≠ y) (hz : y ⤳ z) (hzy : z ≠ y) : x = z := by
  let L := Y.residueField y
  obtain ⟨W, hW⟩ :=
    OAI.RingTheory.LogValuation.exists_subring_extension O (algebraMap K L)
  let b : O →+* W := toMap hW
  let : Algebra O W := b.toAlgebra
  have : IsScalarTower O W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O W := ⟨fun w => isIntegral_algebraMap_iff.mp
    (SectionConjecture.Standard.isIntegral_of_mem_of_henselian hW w.property)⟩
  let g : Spec (.of W) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom b)
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  let sq : ValuativeCommSq f :=
    { R := W
      K := L
      i₁ := Y.fromSpecResidueField y
      i₂ := g
      commSq := ⟨by
        change Y.fromSpecResidueField y ≫ f =
          Spec.map (CommRingCat.ofHom (algebraMap W L)) ≫ Spec.map (CommRingCat.ofHom b)
        rw [hy, ← Spec.map_comp]
        rfl⟩ }
  have hf : ValuativeCriterion.Existence f :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed f)).1
  obtain ⟨⟨l⟩⟩ := hf sq
  let φ : Spec (.of W) ⟶ Y := l.l
  have hφ : φ ≫ f = g := l.fac_right
  have : UniversallyClosed (φ ≫ f) := hφ ▸ (inferInstance : UniversallyClosed g)
  have : UniversallyClosed φ := UniversallyClosed.of_comp_of_isSeparated φ f
  have hbot : (Spec.map (CommRingCat.ofHom (algebraMap W L))) (⊥ : PrimeSpectrum L) =
      (⊥ : PrimeSpectrum W) :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (IsFractionRing.injective W L))
  have hyφ : φ (⊥ : PrimeSpectrum W) = y := by
    have h := congrArg (fun m : Spec L ⟶ Y => m (⊥ : PrimeSpectrum L)) l.fac_left
    change φ ((Spec.map (CommRingCat.ofHom (algebraMap W L))) (⊥ : PrimeSpectrum L)) =
      Y.fromSpecResidueField y (⊥ : PrimeSpectrum L) at h
    exact (congrArg (fun t : PrimeSpectrum W => φ t) hbot.symm).trans
      (h.trans (Scheme.fromSpecResidueField_apply (X := Y) y (⊥ : PrimeSpectrum L)))
  have hrange : closure ({y} : Set Y) ⊆ Set.range φ :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨(⊥ : PrimeSpectrum W), hyφ⟩) φ.isClosedMap.isClosed_range
  have hpoints (t : PrimeSpectrum W) : t = ⊥ ∨ t = closedPoint W := by
    by_cases h : t.asIdeal.under O = ⊥
    · exact Or.inl <| PrimeSpectrum.ext (Ideal.IsIntegral.eq_bot_of_under_eq_bot O h)
    · apply Or.inr
      have ht : (t.asIdeal.under O).IsMaximal :=
        (inferInstance : (t.asIdeal.under O).IsPrime).isMaximal_of_ne_bot h
      exact PrimeSpectrum.ext <|
        eq_maximalIdeal (Ideal.IsIntegral.isMaximal_of_isMaximal_under t.asIdeal ht)
  have heq {p : Y} (hp : y ⤳ p) (hpy : p ≠ y) : p = φ (closedPoint W) := by
    obtain ⟨t, rfl⟩ := hrange hp.mem_closure
    rcases hpoints t with rfl | rfl
    · exact (hpy hyφ).elim
    · rfl
  exact (heq hx hxy).trans (heq hz hzy).symm

/-- On a proper normal model over a henselian DVR, a point whose residue field is algebraic over
the fraction field has at most one strict specialization (the closure step of N1b.1, #2309). -/
theorem NormalModel.unique_specialization_of_residue_algebra
    [IsDiscreteValuationRing O] [HenselianLocalRing O] (𝒳 : X.NormalModel O)
    {y x z : 𝒳.sch.left}
    (hres : ∃ a : K →+* 𝒳.sch.left.residueField y,
      𝒳.sch.left.fromSpecResidueField y ≫ 𝒳.sch.hom =
        Spec.map (CommRingCat.ofHom (a.comp (algebraMap O K))) ∧
      (letI := a.toAlgebra; Algebra.IsAlgebraic K (𝒳.sch.left.residueField y)))
    (hx : y ⤳ x) (hxy : x ≠ y) (hz : y ⤳ z) (hzy : z ≠ y) : x = z := by
  obtain ⟨a, ha, halg⟩ := hres
  let : Algebra K (𝒳.sch.left.residueField y) := a.toAlgebra
  let : Algebra.IsAlgebraic K (𝒳.sch.left.residueField y) := halg
  exact unique_specialization_of_algebraic 𝒳.sch.hom ha hx hxy hz hzy

end SectionConjecture.SmoothProjCurve
