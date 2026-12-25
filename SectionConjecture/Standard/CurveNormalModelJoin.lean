import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Curves.Places

/-!
# A normal model dominating finitely many (the split of N1j)

N1j (`SmoothProjCurve.NormalModel.exists_join`, #2236, `Standard/CurveNormalModels.lean`) says
that valuations of components of the special fibres of finitely many normal models of a curve `X`
over a discrete valuation ring `O` are valuations of components of a single normal model. It
splits into a construction and a local argument:

* N1j.1 `NormalModel.exists_dominating`: finitely many normal models are dominated by a single
  one, through morphisms over `O` compatible with the generic points;
* N1j.2 `NormalModel.exists_isComponentValuation_of_hom` (proved): the valuation of a component
  of a normal model is the valuation of a component of every normal model dominating it.

The second step uses the valuative criteria of properness and separatedness, and the generizations
of a point as the primes of its local ring; no dimension theory is needed.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- **Standard result.** (N1j.1 of the split of S1, #1977.) Let `O` be a discrete valuation ring
of a field `K` of characteristic `0` and `X` a smooth projective curve over `K` with function
field `F` (through the flat monomorphism `η`). Finitely many normal models `𝒳_i` of `X` over `O`
are dominated by a single normal model `𝒴`: there are morphisms `p_i : 𝒴 → 𝒳_i` over `O`,
compatible with the generic points `Spec F → 𝒴` and `Spec F → 𝒳_i`. For no models at all, this
is the existence of a normal model.

Proof in the literature. The identifications of the generic fibres with `X` give a morphism from
`X` to the fibre product `𝒫` of the `𝒳_i` over `O`: the diagonal `X → X^n`, a closed immersion
into the generic fibre of `𝒫`. Let `𝒵` be the closure of its image, an integral closed subscheme of
`𝒫` with generic fibre `X`, and `𝒴` the normalization of `𝒵`. It is finite over `𝒵`, as `O` is a
discrete valuation ring with fraction field of characteristic `0`, hence excellent
(A. Grothendieck, J. Dieudonné, EGA IV₂, Scholie 7.8.3), so `𝒴` is projective over `O`. It is
integral and normal, flat over `O` as it dominates `Spec O`, and its generic fibre is the
normalization of `X`, that is `X`. The projections `p_i : 𝒴 → 𝒵 → 𝒳_i` restrict to the identity
of `X` on the generic fibres, so they are compatible with the generic points. For no models, take
for `𝒵` the closure in `ℙⁿ_O` of `X ⊆ ℙⁿ_K`. See Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Oxford, 2002, §8.3, Proposition 3.4 and Exercise 3.4; J. Rüth, *Models of curves and
valuations*, PhD thesis, Ulm, 2014, Chapter 3.

Searched Mathlib, TauCeti and openai/math. Mathlib has fibre products and the relative
normalization `Scheme.Hom.normalization` (`Mathlib/AlgebraicGeometry/Normalization.lean`), which is
integral over the base but not shown to be finite over it; openai/math proves that normalizations
are finite over a field of characteristic `0`
(`AlgebraicGeometry.Scheme.Hom.finite_fromNormalization`,
`NumberTheory/Transcendence/Geo/Scheme/Normalize.lean`), not over a discrete valuation ring. None
has excellent rings, or models dominating others.

This needs further decomposition. -/
theorem NormalModel.exists_dominating [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) {ι : Type} [Finite ι] (𝒳 : ι → X.NormalModel O) :
    ∃ (𝒴 : X.NormalModel O) (p : ∀ i, 𝒴.sch ⟶ (𝒳 i).sch),
      ∀ i, 𝒴.genericPoint η ≫ (p i).left = (𝒳 i).genericPoint η := by
  sorry

namespace NormalModel

/-- The generic point `Spec F → 𝒳` of a normal model is flat if `η` is. -/
theorem flat_genericPoint (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left) : Flat (𝒳.genericPoint η) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap O K))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat K (nonZeroDivisors O)))
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  unfold genericPoint
  infer_instance

/-- If `η` is flat, the generic point `Spec F → 𝒳` of a normal model maps the point of `Spec F`
to the generic point of `𝒳`. -/
theorem genericPoint_apply (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left) (x : Spec (.of F)) :
    𝒳.genericPoint η x = _root_.genericPoint 𝒳.sch.left := by
  have := 𝒳.flat_genericPoint η hη
  obtain ⟨x', -, hx'⟩ := Flat.generalizingMap (𝒳.genericPoint η)
    (genericPoint_specializes (𝒳.genericPoint η x))
  rwa [Subsingleton.elim x' x] at hx'

/-- **Component valuations pull back along a dominating morphism** (N1j.2 of the split of S1,
#1977). Let `p : 𝒴 → 𝒳` be a morphism over `O` of normal models of `X`, compatible with the
generic points `Spec F → 𝒴` and `Spec F → 𝒳`, where `η` is flat. If `v` is the valuation of a
component of the special fibre of `𝒳`, it is the valuation of a component of the special fibre
of `𝒴`.

The morphism `φ : Spec v → 𝒳` lifts to `ψ : Spec v → 𝒴` by the valuative criterion of properness,
and `ψ ≫ p = φ` by the valuative criterion of separatedness. As `ψ` maps the generic point of
`Spec v` to that of `𝒴`, its stalk map at the closed point is injective; the stalk map of `φ` is an
isomorphism, so both the stalk map of `ψ` and that of `p` are. Then `p` is injective on the
generizations of `ζ = ψ(𝔪_v)`, which makes `ζ` a component point as `p(ζ)` is one. -/
theorem exists_isComponentValuation_of_hom {𝒳 𝒴 : X.NormalModel O}
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left) (p : 𝒴.sch ⟶ 𝒳.sch)
    (hp : 𝒴.genericPoint η ≫ p.left = 𝒳.genericPoint η) {v : ValuationSubring F}
    {ξ : 𝒳.sch.left} (h : 𝒳.IsComponentValuation η v ξ) :
    ∃ ζ, 𝒴.IsComponentValuation η v ζ := by
  obtain ⟨hξ, φ, hφ, rfl, hiso⟩ := h
  -- `φ` followed by `𝒳 → Spec O` lifts to `ψ : Spec v → 𝒴`, as `𝒴` is proper over `O` ...
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : Spec (.of v) ⟶ 𝒴.sch.left,
      Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ ψ = 𝒴.genericPoint η ∧
        ψ ≫ 𝒴.sch.hom = φ ≫ 𝒳.sch.hom := by
    have hex : ValuativeCriterion.Existence 𝒴.sch.hom :=
      (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed 𝒴.sch.hom)).1
    let sq : ValuativeCommSq 𝒴.sch.hom :=
      { R := v
        K := F
        i₁ := 𝒴.genericPoint η
        i₂ := φ ≫ 𝒳.sch.hom
        commSq := ⟨by rw [reassoc_of% hφ, ← hp, Category.assoc, Over.w p]⟩ }
    obtain ⟨ψ, hψ₁, hψ₂⟩ := (hex sq).exists_lift
    exact ⟨ψ, hψ₁, hψ₂⟩
  -- ... and `ψ ≫ p = φ`, as `𝒳` is separated over `O`
  obtain rfl : ψ ≫ p.left = φ := by
    let sq : ValuativeCommSq 𝒳.sch.hom :=
      { R := v
        K := F
        i₁ := 𝒳.genericPoint η
        i₂ := φ ≫ 𝒳.sch.hom
        commSq := ⟨by rw [← hφ, Category.assoc]⟩ }
    have := IsSeparated.valuativeCriterion 𝒳.sch.hom sq
    exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := sq.commSq.LiftStruct)
      ⟨ψ ≫ p.left, by rw [← Category.assoc, hψ₁, hp], by rw [Category.assoc, Over.w p, hψ₂]⟩
      ⟨_, hφ, rfl⟩)
  have hiso' : IsIso (p.left.stalkMap (ψ (closedPoint v)) ≫ ψ.stalkMap (closedPoint v)) :=
    (congrArg (fun t ↦ IsIso t) (Scheme.Hom.stalkMap_comp ψ p.left (closedPoint v))).mp hiso
  have hξ' : 𝒳.IsComponentPoint (p.left (ψ (closedPoint v))) := hξ
  -- `𝒪_{𝒴,ζ} → v → F` is injective: it is the generic point of `𝒴` through `Spec 𝒪_{𝒴,ζ}`
  have hb : Function.Injective (Scheme.stalkClosedPointTo ψ).hom := by
    let g := Scheme.stalkClosedPointTo ψ ≫ CommRingCat.ofHom (algebraMap v F)
    have hfac : Spec.map g ≫ 𝒴.sch.left.fromSpecStalk (ψ (closedPoint v)) =
        𝒴.genericPoint η := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hψ₁]
    have hpt : 𝒴.sch.left.fromSpecStalk (ψ (closedPoint v)) (Spec.map g (closedPoint F)) =
        _root_.genericPoint 𝒴.sch.left :=
      (congrArg (fun f ↦ f (closedPoint F)) hfac).trans (genericPoint_apply 𝒴 η hη _)
    let b : PrimeSpectrum (𝒴.sch.left.presheaf.stalk (ψ (closedPoint v))) :=
      ⟨⊥, Ideal.isPrime_bot⟩
    have hspec : Spec.map g (closedPoint F) ⤳ b := by
      apply ((𝒴.sch.left.fromSpecStalk _).isEmbedding.isInducing.specializes_iff).mp
      exact (congrArg (· ⤳ 𝒴.sch.left.fromSpecStalk _ b) hpt).mpr (genericPoint_specializes _)
    have hle := (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
      ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
    have hg : Function.Injective g.hom := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      have hx' : x ∈ PrimeSpectrum.asIdeal (Spec.map g (closedPoint F)) :=
        show g.hom x ∈ (closedPoint F).asIdeal from hx ▸ zero_mem _
      simpa [b] using hle hx'
    exact fun a a' haa' ↦ hg (congrArg (algebraMap v F) haa')
  -- so the stalk maps of `ψ` and `p` at the closed point are isomorphisms
  have : Mono (ψ.stalkMap (closedPoint v)) := ConcreteCategory.mono_of_injective _
    fun a a' haa' ↦ hb (congrArg (stalkClosedPointIso (.of v)).hom.hom haa')
  have : IsSplitEpi (ψ.stalkMap (closedPoint v)) := IsSplitEpi.mk'
    ⟨inv (p.left.stalkMap (ψ (closedPoint v)) ≫ ψ.stalkMap (closedPoint v)) ≫
      p.left.stalkMap (ψ (closedPoint v)), by simp only [Category.assoc, IsIso.inv_hom_id]⟩
  have hψiso : IsIso (ψ.stalkMap (closedPoint v)) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (p.left.stalkMap (ψ (closedPoint v))) :=
    IsIso.of_isIso_comp_right _ (ψ.stalkMap (closedPoint v))
  -- `ζ = ψ(𝔪_v)` is a component point: `p` is injective on its generizations
  have hw (z : 𝒴.sch.left) : 𝒳.sch.hom (p.left z) = 𝒴.sch.hom z :=
    congrArg (fun f ↦ f z) (Over.w p)
  refine ⟨ψ (closedPoint v), ⟨(hw _).symm.trans hξ'.1, fun x hx hxζ ↦ ?_⟩, ψ, hψ₁, rfl, hψiso⟩
  have hpx : p.left x = p.left (ψ (closedPoint v)) :=
    hξ'.2 (p.left x) ((hw x).trans hx) (hxζ.map p.left.continuous)
  have hinj : Function.Injective
      (Spec.map (p.left.stalkMap (ψ (closedPoint v))) ≫ 𝒳.sch.left.fromSpecStalk _) :=
    (Spec.map (p.left.stalkMap _) ≫ 𝒳.sch.left.fromSpecStalk _).isEmbedding.injective
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk p.left (x := ψ (closedPoint v))] at hinj
  obtain ⟨q, rfl⟩ := Scheme.range_fromSpecStalk.ge hxζ
  obtain rfl : q = closedPoint _ :=
    hinj (hpx.trans (congrArg (fun z ↦ p.left z) Scheme.fromSpecStalk_closedPoint.symm))
  exact Scheme.fromSpecStalk_closedPoint

end NormalModel

end SectionConjecture.SmoothProjCurve
