import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Foundations.GaussValuation
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.NormalizationModel
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# Realizing a divisorial valuation on a normal model (the split of N1a)

N1a (`SmoothProjCurve.exists_normalModel_isComponentValuation`, #2242) says that a valuation ring
`v` of the function field `F` of a curve `X` over `K`, lying over a discrete valuation ring
`O ⊆ K` and with residue field a function field over `κ(O)`, is the valuation of a component of the
special fibre of a normal model of `X`. Choose `f ∈ v` with transcendental residue over `κ(O)`, and
let `A` be the integral closure of `O[f]` in `F`. The proof divides into a step of commutative
algebra and a step of geometry:

* N1a.1 `ValuationSubring.eq_localization_integralClosure`: `v` is the localization of `A` at the
  centre of `v` (Gauss valuation and Krull–Akizuki);
* N1a.2 `SmoothProjCurve.exists_normalModel_integralClosure` (proved): the normalization of `ℙ¹_O`
  in `X` through `f` is a normal model of `X`, with `Spec A` as an open chart.

`NormalModel.isComponentValuation_of_chart` (proved) puts the two together: a valuation ring that is
the localization of an open affine chart of a normal model at its centre is the valuation of a
component of the special fibre.

The split was checked by roed-math on #1977.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {F : Type} [Field F] [Algebra K F]

/-- **Standard result.** (N1a.1 of the split of S1, #1977.) Let `O ⊆ K` be a discrete valuation
ring, `F/K` a function field of one variable, `v` a valuation ring of `F` over `O`, and `f ∈ v` an
element whose residue is transcendental over `κ(O)`. Let `A` be the integral closure of `O[f]` in
`F`. Then `f` is transcendental over `K`, `v` is a discrete valuation ring, `A ⊆ v`, and `v` is the
localization of `A` at `𝔪_v ∩ A`: every `x ∈ v` is `a / s` with `a, s ∈ A` and `s` a unit of `v`.

Proof in the literature.
* `f` is transcendental over `K`: scale an algebraic relation so that its coefficients have
  minimal valuation `0`, and reduce it.
* `v ∩ K(f)` is the Gauss valuation, that is the discrete valuation ring `O[f]_{(π)}`, as the
  residue of `f` is transcendental: A. J. Engler, A. Prestel, *Valued Fields*, Springer, 2005,
  Corollary 2.2.2.
* `F/K(f)` is finite, so the integral closure `B` of `O[f]_{(π)}` in `F` is a semilocal Dedekind
  domain (Krull–Akizuki: H. Matsumura, *Commutative Ring Theory*, Cambridge, 1986, Theorem 11.7),
  whose localizations are the valuation rings of `F` over `O[f]_{(π)}` (J.-P. Serre, *Local
  Fields*, Springer GTM 67, 1979, I, §4). `v` is one of them, and `B` is the localization of `A` at
  `O[f] ∖ (π)`.

No assumption on the characteristic is needed.

Searched Mathlib, TauCeti and openai/math. TauCeti has Krull–Akizuki without separability
(`TauCeti.IsIntegralClosure.isDedekindDomain`), Mathlib the localization of integral closures
(`IsLocalization.integralClosure`), and this repository extensions of a valuation in a finite
extension (`Foundations/FundamentalInequality.lean`). None has the Gauss valuation of `K(f)` in this
form, or the statement.

Proof: from `GaussValuation.transcendental_of_transcendental_residue`,
`GaussValuation.isDiscreteValuationRing_of_transcendental_residue`,
`GaussValuation.mem_of_isIntegral_adjoin` and `GaussValuation.exists_mul_eq_of_mem`, with the
finiteness of `F / K(f)` from TauCeti's `IsFunctionField.finiteDimensional_adjoin`. -/
theorem ValuationSubring.eq_localization_integralClosure [Algebra O F] [IsScalarTower O K F]
    [IsDiscreteValuationRing O] (hF : IsCurveFunctionField K F) (v : ValuationSubring F)
    (hv : v.comap (algebraMap K F) = O) (f : F) (hfv : f ∈ v)
    (hf : letI := FundamentalInequality.residueAlgebra hv
      Transcendental (ResidueField O) (residue v ⟨f, hfv⟩)) :
    Transcendental K f ∧ IsDiscreteValuationRing v ∧
      (∀ a ∈ integralClosure (Algebra.adjoin O {f}) F, a ∈ v) ∧
      ∀ x ∈ v, ∃ a ∈ integralClosure (Algebra.adjoin O {f}) F,
        ∃ s ∈ integralClosure (Algebra.adjoin O {f}) F, v.valuation s = 1 ∧ x * s = a := by
  have hfK := GaussValuation.transcendental_of_transcendental_residue hv hfv hf
  have : Algebra.EssFiniteType K F := IntermediateField.fg_top_iff.mp hF.fg
  have : FiniteDimensional (IntermediateField.adjoin K {f}) F :=
    (TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hF.trdeg_eq_one).finiteDimensional_adjoin hfK
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K {f}) F :=
    Algebra.IsAlgebraic.of_finite _ F
  exact ⟨hfK, GaussValuation.isDiscreteValuationRing_of_transcendental_residue hv hfv hf,
    fun a ha ↦ GaussValuation.mem_of_isIntegral_adjoin hv hfv ha,
    fun x hx ↦ GaussValuation.exists_mul_eq_of_mem hv hfv hf hx⟩

namespace SmoothProjCurve

variable {X : SmoothProjCurve K}

/-- **Standard result.** (N1a.2 of the split of S1, #1977.) Let `O` be a discrete valuation ring of
a field `K` of characteristic `0`, `X` a smooth projective curve over `K` with function field `F`
(through the flat monomorphism `η`), and `f ∈ F` transcendental over `K`. Let `A` be the integral
closure of `O[f]` in `F`. Then there is a normal model `𝒳` of `X` over `O` with an open immersion
`Spec A → 𝒳` compatible with the generic points.

`𝒳` is the normalization of `ℙ¹_O` in `F`, through the map `Spec F → ℙ¹_O` given by `f`: Q. Liu,
*Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.1.2 and §8.3. The proof
(`Normalization.exists_normalModel`, `Standard/NormalizationModel.lean`) uses the map `q : X → ℙ¹_O`
that extends it, and normalizes `ℙ¹_O` in `X`.
* `f` extends to a morphism `X → ℙ¹_K`, as `X` is a smooth curve, and this is finite, as `f` is not
  constant (`exists_curve_to_line`).
* The generic fibre of the normalization is the normalization of `ℙ¹_K` in `X`, which is `X`, as
  `X → ℙ¹_K` is finite (`isPullback_toNormalization`). So the uniqueness of the curve with function
  field `F` is not needed.
* The charts over `Spec O[f]` and `Spec O[1/f]` are `Spec A` and `Spec A'`, with `A'` the integral
  closure of `O[1/f]` in `F`. They are normal, and finite over `O[f]` and `O[1/f]`, since these are
  noetherian and integrally closed and `F/K(f)` is separable (M. Atiyah, I. Macdonald, *Introduction
  to Commutative Algebra*, Addison-Wesley, 1969, Proposition 5.17;
  `finite_and_isIntegrallyClosed_chart`). So `𝒳` is finite over `ℙ¹_O`, hence projective over `O`.
* `𝒳` is integral, and flat over `O` since it is torsion-free (`flat_of_isDominant`).

It uses Mathlib's normalization of a scheme in another
(`AlgebraicGeometry.Scheme.Hom.normalization`: affine charts, base change along smooth morphisms),
and from openai/math projective space over a base with its standard charts (`PSpace.relChart`), the
extension of maps from the generic point of a smooth curve to proper schemes, and the finiteness of
nonconstant maps from it (`AlgebraicGeometry/NumericalDimension/`). -/
theorem exists_normalModel_integralClosure [Algebra O F] [IsScalarTower O K F] [CharZero K]
    [IsDiscreteValuationRing O] (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (f : F) (hf : Transcendental K f) :
    ∃ (𝒳 : X.NormalModel O)
      (ι : Spec (.of (integralClosure (Algebra.adjoin O {f}) F)) ⟶ 𝒳.sch.left),
      IsOpenImmersion ι ∧
        Spec.map (CommRingCat.ofHom (algebraMap (integralClosure (Algebra.adjoin O {f}) F) F)) ≫
          ι = 𝒳.genericPoint η :=
  have ⟨t, ht, hfin⟩ := hF.isFunctionField.exists_finite
  Normalization.exists_normalModel X η hη ⟨t, ht, hfin⟩ f hf

/-- The generic point `Spec F → 𝒳` lies over `Spec F → Spec K → Spec O`. -/
theorem NormalModel.genericPoint_comp_hom (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) :
    𝒳.genericPoint η ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) := by
  have h1 : 𝒳.generic.inv.left ≫ pullback.snd _ _ = X.toOver.hom := Over.w 𝒳.generic.inv
  have h2 : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)) := Over.w η
  rw [genericPoint, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc _ _
    (Spec.map _), h1, ← Category.assoc, h2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- An open immersion of schemes induces isomorphisms of stalks. (Below, instance search does not
find this for the point in question, so it is a lemma.) -/
private theorem isIso_stalkMap_of_isOpenImmersion {X Y : Scheme} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : IsIso (f.stalkMap x) :=
  inferInstance

/-- A bijectivity criterion for the map of local rings `A_𝔭 → v_𝔪` along an inclusion `i : A → v`
of a domain in a local domain, where every element of `v` is `a / s` with `s ∈ A` a unit of `v`. -/
theorem localRingHom_bijective_of_forall_exists {A v : Type} [CommRing A] [CommRing v]
    [IsDomain v] [IsLocalRing v] (i : A →+* v) (hi : Function.Injective i)
    (h : ∀ x : v, ∃ a s : A, IsUnit (i s) ∧ x * i s = i a) :
    Function.Bijective (Localization.localRingHom ((maximalIdeal v).comap i) (maximalIdeal v) i
      rfl) := by
  have hle : (maximalIdeal v).primeCompl ≤ nonZeroDivisors v :=
    (maximalIdeal v).primeCompl_le_nonZeroDivisors
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq ((maximalIdeal v).comap i).primeCompl z
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨m, hm⟩ := hz
    have ha : i a = 0 := (mul_eq_zero.mp hm).resolve_left (nonZeroDivisors.ne_zero (hle m.2))
    rw [(map_eq_zero_iff i hi).mp ha, IsLocalization.mk'_zero]
  · intro z
    obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq (maximalIdeal v).primeCompl z
    obtain ⟨u, hu⟩ : IsUnit (t : v) := IsLocalRing.notMem_maximalIdeal.mp t.2
    obtain ⟨a, s, hs, has⟩ := h (y * ↑u⁻¹)
    refine ⟨IsLocalization.mk' _ a (⟨s, by simpa using hs⟩ :
      ((maximalIdeal v).comap i).primeCompl), ?_⟩
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq]
    refine congrArg _ ?_
    change (t : v) * i a = i s * y
    rw [← has, ← hu]
    linear_combination (y * i s) * u.mul_inv

/-- **A valuation ring that is the localization of a chart is a component valuation.** Let `𝒳` be a
normal model of `X` over `O`, `ι : Spec A → 𝒳` an open immersion with `A ⊆ F`, compatible with the
generic points, and `v` a discrete valuation ring of `F` over `O` that contains `A`, such that every
element of `v` is `a / s` with `a, s ∈ A` and `s` a unit of `v`. Then `v` is the valuation of a
component of the special fibre of `𝒳`. -/
theorem NormalModel.isComponentValuation_of_chart [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) (v : ValuationSubring F)
    [IsDiscreteValuationRing v] (hv : v.comap (algebraMap K F) = O) (A : Subring F)
    (ι : Spec (.of A) ⟶ 𝒳.sch.left) [IsOpenImmersion ι]
    (hι : Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ ι = 𝒳.genericPoint η)
    (hA : ∀ a ∈ A, a ∈ v) (h : ∀ x ∈ v, ∃ a ∈ A, ∃ s ∈ A, v.valuation s = 1 ∧ x * s = a) :
    ∃ ξ, 𝒳.IsComponentValuation η v ξ := by
  let i : A →+* v := Subring.inclusion (S := A) (T := v.toSubring) hA
  have hi : Function.Injective i := Subring.inclusion_injective _
  have hiF : (algebraMap v F).comp i = algebraMap A F := rfl
  have h' : ∀ x : v, ∃ a s : A, IsUnit (i s) ∧ x * i s = i a := fun x => by
    obtain ⟨a, ha, s, hs, hs1, e⟩ := h x x.2
    exact ⟨⟨a, ha⟩, ⟨s, hs⟩, (v.valuation_eq_one_iff _).mpr hs1, Subtype.ext e⟩
  -- the structure map of the chart is `O → A`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* A, ι ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom ψ) :=
    ⟨(Spec.preimage (ι ≫ 𝒳.sch.hom)).hom, (Spec.map_preimage _).symm⟩
  have hψF : (algebraMap A F).comp ψ = (algebraMap K F).comp (algebraMap O K) := by
    have e := 𝒳.genericPoint_comp_hom η
    rw [← hι, Category.assoc, hψ, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hiψ : i.comp ψ = FundamentalInequality.toMap hv :=
    RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun hψF x)
  have := FundamentalInequality.isLocalHom_toMap hv
  have hφ : (Spec.map (CommRingCat.ofHom i) ≫ ι) ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hv)) := by
    rw [Category.assoc, hψ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hiψ]
  refine ⟨(Spec.map (CommRingCat.ofHom i) ≫ ι).base (closedPoint v), ⟨?_, ?_⟩,
    Spec.map (CommRingCat.ofHom i) ≫ ι, ?_, rfl, ?_⟩
  · change ((Spec.map (CommRingCat.ofHom i) ≫ ι) ≫ 𝒳.sch.hom).base (closedPoint v) = _
    rw [hφ]
    exact comap_closedPoint (FundamentalInequality.toMap hv)
  · intro x hx hxξ
    obtain ⟨q, rfl⟩ : x ∈ ι.opensRange := hxξ.mem_open ι.opensRange.2 ⟨_, rfl⟩
    have hq : q ⤳ (Spec.map (CommRingCat.ofHom i)).base (closedPoint v) :=
      ι.isOpenEmbedding.isInducing.specializes_iff.mp hxξ
    refine congrArg ι.base (PrimeSpectrum.ext (le_antisymm
      ((PrimeSpectrum.le_iff_specializes _ _).mpr hq) fun a ha => ?_))
    have hqO : q.asIdeal.comap ψ = maximalIdeal O := by
      have e : (ι ≫ 𝒳.sch.hom).base q = closedPoint O := hx
      rw [hψ] at e
      exact congrArg PrimeSpectrum.asIdeal e
    -- a power of `a` is divisible in `v` by a uniformizer `π` of `O`
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hπq : ψ π ∈ q.asIdeal := by
      change π ∈ q.asIdeal.comap ψ
      rw [hqO]
      exact (mem_maximalIdeal π).mpr hπ.not_isUnit
    have hψ0 : i (ψ π) ≠ 0 := fun h0 => hπ.ne_zero <| Subtype.ext <|
      (algebraMap K F).injective <| by
        have h1 := (DFunLike.congr_fun hψF π).symm.trans (congrArg (algebraMap v F) h0)
        exact h1.trans ((map_zero _).trans (map_zero (algebraMap K F)).symm)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (s := Ideal.span {i (ψ π)}) (by simpa using hψ0) hϖ
    have hav : i a ∈ maximalIdeal v := ha
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hav
    obtain ⟨z, hz⟩ : i (ψ π) ∣ i a ^ n := by
      rw [← Ideal.mem_span_singleton, hn, Ideal.mem_span_singleton]
      exact pow_dvd_pow_of_dvd hav n
    obtain ⟨b, s, hs, hzs⟩ := h' z
    have hmem : a ^ n * s ∈ q.asIdeal := by
      have : a ^ n * s = ψ π * b := hi (by rw [map_mul, map_mul, map_pow, hz, mul_assoc, hzs])
      rw [this]
      exact q.asIdeal.mul_mem_right _ hπq
    refine q.2.mem_of_pow_mem n ((q.2.mem_or_mem hmem).resolve_right fun hsq => ?_)
    exact (mem_maximalIdeal _).mp ((PrimeSpectrum.le_iff_specializes _ _).mpr hq hsq) hs
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hiF, hι]
  · have hbij := localRingHom_bijective_of_forall_exists i hi h'
    have : IsIso ((Spec.map (CommRingCat.ofHom i)).stalkMap (closedPoint v)) :=
      ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom i) (closedPoint v))).mpr
          ((ConcreteCategory.isIso_iff_bijective _).mpr hbij)
    have e := Scheme.Hom.stalkMap_comp (Spec.map (CommRingCat.ofHom i)) ι (closedPoint v)
    exact (congrArg (fun t => IsIso t) e).mpr (IsIso.comp_isIso'
      (isIso_stalkMap_of_isOpenImmersion ι _) this)

end SmoothProjCurve

end SectionConjecture
