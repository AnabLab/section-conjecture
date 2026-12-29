import SectionConjecture.Standard.FibrewiseCartier
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Content

/-!
# The zero scheme of a section on a family of curves (#2341)

Let `X → S` be flat, of finite type, with geometrically reduced fibres, over an affine Noetherian
base, and `f : Y → T` its base change to an arbitrary `T → S`. Let `s` be an element of a local
ring `𝒪_{Y, y}` such that `𝒪_{Y, y} ⧸ s` is quasi-finite over `𝒪_{T, f y}`. Then `s` is a
non-zero-divisor and `𝒪_{Y, y} ⧸ s` is flat over `𝒪_{T, f y}`, unless `y` is an isolated point of
its fibre (`regular_and_flat_or_quasiFiniteAt`). This is the fibrewise criterion for relative
effective Cartier divisors (The Stacks Project, Tag 062Y).

Over a discrete valuation ring, if the fibres are geometrically connected and the special fibre has
positive dimension, then no point of a fibre is isolated (`not_quasiFiniteAt`): the special fibre of
a flat family with a generic fibre of one point has dimension `0`
(`not_subsingleton_genericFibre`).

Together, if the zero scheme `Z` of a section on `Y` is quasi-finite over `T`, then it is a relative
effective Cartier divisor, flat over `T`
(`isRegular_and_flat_of_locallyQuasiFinite`). The points of `T` over which `Z` is finite and
contained in a given open set form an open set (`exists_opens_mem_iff`).
-/

open CategoryTheory Limits AlgebraicGeometry TensorProduct IsLocalRing

namespace SectionConjecture.Standard.FibrewiseCartier

universe u

section Scheme

/-- If `X → S` has geometrically reduced fibres, the coordinate ring of an affine open of `X` stays
reduced after base change to a field. -/
theorem isReduced_tensor {X S : Scheme.{u}} (π : X ⟶ S) [IsAffine S] [GeometricallyReduced π]
    {W : X.Opens} (hW : IsAffineOpen W) {K : Type u} [Field K] (φ : Γ(S, ⊤) →+* K) :
    letI := φ.toAlgebra
    letI := (π.appLE ⊤ W le_top).hom.toAlgebra
    IsReduced (K ⊗[Γ(S, ⊤)] Γ(X, W)) := by
  let := φ.toAlgebra
  let := (π.appLE ⊤ W le_top).hom.toAlgebra
  let k : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom φ) ≫ S.isoSpec.inv
  let i := hW.fromSpec
  have hi : i ≫ π = Spec.map (π.appLE ⊤ W le_top) ≫ S.isoSpec.inv := by
    have := IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top S) hW le_top
    rw [← this, IsAffineOpen.fromSpec_top]
  have : IsReduced (pullback π k) :=
    GeometricallyReduced.geometrically_isReduced k _ _ (.of_hasPullback _ _)
  have : IsReduced (pullback (i ≫ π) k) :=
    isReduced_of_isOpenImmersion (pullback.map (i ≫ π) k π k i (𝟙 _) (𝟙 _) (by simp) (by simp))
  let a := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) K))
  let b := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) Γ(X, W)))
  let e : pullback a b ⟶ pullback (i ≫ π) k := (pullbackSymmetry a b).hom ≫
    pullback.map b a (i ≫ π) k (𝟙 _) (𝟙 _) S.isoSpec.inv
      (by rw [Category.id_comp, hi]; rfl) (by rw [Category.id_comp])
  have : IsReduced (Spec (.of (K ⊗[Γ(S, ⊤)] Γ(X, W)))) :=
    isReduced_of_isOpenImmersion ((pullbackSpecIso Γ(S, ⊤) K Γ(X, W)).inv ≫ e)
  exact (affine_isReduced_iff _).mp this

/-- **The fibrewise criterion for relative effective Cartier divisors** (The Stacks Project, Tag
062Y) at a point `y` of a base change `f : Y → T` of a flat family `X → S` with geometrically
reduced fibres: if `𝒪_{Y, y} ⧸ s` is quasi-finite over `𝒪_{T, f y}`, then `s` is a
non-zero-divisor and the quotient is flat, unless `y` is isolated in its fibre. -/
theorem regular_and_flat_or_quasiFiniteAt {X Y S T : Scheme.{u}} {g : Y ⟶ X} {f : Y ⟶ T}
    {π : X ⟶ S} {h : T ⟶ S} (sq : IsPullback g f π h) [IsAffine S] [IsLocallyNoetherian S]
    [Flat π] [LocallyOfFiniteType π] [GeometricallyReduced π] (y : Y) (s : Y.presheaf.stalk y)
    (hq : ((Ideal.Quotient.mk (Ideal.span {s})).comp (f.stalkMap y).hom).QuasiFinite) :
    (IsSMulRegular (Y.presheaf.stalk y) s ∧
      ((Ideal.Quotient.mk (Ideal.span {s})).comp (f.stalkMap y).hom).Flat) ∨
      f.QuasiFiniteAt y := by
  obtain ⟨_, ⟨U : T.Opens, hU, rfl⟩, hyU, -⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f y)) isOpen_univ
  obtain ⟨_, ⟨W : X.Opens, hW, rfl⟩, hyW, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (g y)) isOpen_univ
  let V : Y.Opens := g ⁻¹ᵁ W ⊓ f ⁻¹ᵁ U
  have hyV : y ∈ V := ⟨hyW, hyU⟩
  have hV : IsAffineOpen V := by
    have : IsAffine _ := isAffineOpen_top S
    have : IsAffine _ := hU
    have : IsAffine _ := hW
    exact .of_isIso (Scheme.Hom.isPullback_resLE sq (US := ⊤) (UT := U) (UX := W) le_top le_top
      rfl).isoPullback.hom
  have hp := (isIso_pushoutSection_iff sq (US := ⊤) (UT := U) (UX := W) le_top le_top rfl).mp
    (isIso_pushoutSection_of_isAffineOpen sq le_top le_top rfl (isAffineOpen_top S) hU hW)
  let R₀ := Γ(S, ⊤)
  let A₀ := Γ(T, U)
  let B := Γ(X, W)
  let C₀ := Γ(Y, V)
  let A := T.presheaf.stalk (f y)
  let L := Y.presheaf.stalk y
  let i1 : Algebra R₀ A₀ := (h.appLE ⊤ U le_top).hom.toAlgebra
  let i2 : Algebra R₀ B := (π.appLE ⊤ W le_top).hom.toAlgebra
  let i3 : Algebra A₀ C₀ := (f.appLE U V inf_le_right).hom.toAlgebra
  let i4 : Algebra B C₀ := (g.appLE W V inf_le_left).hom.toAlgebra
  let i5 : Algebra R₀ C₀ := ((algebraMap A₀ C₀).comp (algebraMap R₀ A₀)).toAlgebra
  let i6 : Algebra A₀ A := (T.presheaf.germ U (f y) hyU).hom.toAlgebra
  let i7 : Algebra C₀ L := (Y.presheaf.germ V y hyV).hom.toAlgebra
  let i8 : Algebra A L := (f.stalkMap y).hom.toAlgebra
  let i9 : Algebra R₀ A := ((algebraMap A₀ A).comp (algebraMap R₀ A₀)).toAlgebra
  let i10 : Algebra A₀ L := ((algebraMap A L).comp (algebraMap A₀ A)).toAlgebra
  have t1 : IsScalarTower R₀ A₀ C₀ := .of_algebraMap_eq fun _ ↦ rfl
  have t2 : IsScalarTower R₀ B C₀ := .of_algebraMap_eq fun x ↦ congr($(hp.w).hom x).symm
  have t3 : IsScalarTower R₀ A₀ A := .of_algebraMap_eq fun _ ↦ rfl
  have t4 : IsScalarTower A₀ A L := .of_algebraMap_eq fun _ ↦ rfl
  have t5 : IsScalarTower A₀ C₀ L := .of_algebraMap_eq fun x ↦ by
    have : T.presheaf.germ U (f y) hyU ≫ f.stalkMap y =
        f.appLE U V inf_le_right ≫ Y.presheaf.germ V y hyV := by
      rw [f.germ_stalkMap, ← Y.presheaf.germ_res (homOfLE (inf_le_right : V ≤ f ⁻¹ᵁ U)) _ hyV,
        Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map_assoc]
    exact congr($(this).hom x)
  have p1 : Algebra.IsPushout R₀ A₀ B C₀ :=
    (CommRingCat.isPushout_iff_isPushout.mp hp).symm
  have n1 : IsNoetherianRing R₀ :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  have n2 : Algebra.FiniteType R₀ B := π.finiteType_appLE (isAffineOpen_top S) hW le_top
  have n3 : Module.Flat R₀ B := π.flat_appLE (isAffineOpen_top S) hW le_top
  have l1 : IsLocalization.AtPrime A (hU.primeIdealOf ⟨f y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨f y, hyU⟩
  have l2 : IsLocalization.AtPrime L (hV.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  have l3 : IsLocalHom (algebraMap A L) := inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have r1 : IsReduced (ResidueField A ⊗[R₀] B) := isReduced_tensor π hW (algebraMap R₀ _)
  have q1 : Algebra.QuasiFinite A (L ⧸ Ideal.span {s}) := RingHom.quasiFinite_algebraMap.mp hq
  have key := fibrewise_or_quasiFinite (R := R₀) (A₀ := A₀) (B := B) (C₀ := C₀) (A := A) (S := L)
    (hU.primeIdealOf ⟨f y, hyU⟩).asIdeal.primeCompl (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
    r1 s
  refine key.imp (fun h ↦ ⟨h.1, RingHom.flat_algebraMap_iff.mpr h.2⟩) fun h ↦ ?_
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback sq ‹_›
  have n4 : Algebra.FiniteType A₀ C₀ := f.finiteType_appLE hU hV inf_le_right
  exact RingHom.quasiFinite_algebraMap.mpr
    (quasiFinite_of_closedFibre (A₀ := A₀) (C₀ := C₀) (A := A) (S := L)
      (hU.primeIdealOf ⟨f y, hyU⟩).asIdeal (hV.primeIdealOf ⟨y, hyV⟩).asIdeal (h := h))

end Scheme

section DVR

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `B` be flat and of finite type over a discrete valuation ring `R`, with two primes
`q₁ < q₀` in the special fibre. Then the generic fibre has more than one point. Otherwise `B ⊗ K` is
finite over `K = Frac R`, so every `b ∈ B` is a root of a primitive polynomial over `R`; its
reduction shows that `b` is integral on the special fibre, which has dimension `0` then. -/
theorem not_subsingleton_genericFibre {R B : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    [Algebra.FiniteType R B] {q₁ q₀ : Ideal B} [q₁.IsPrime] (hlt : q₁ < q₀)
    (h₁ : q₁.comap (algebraMap R B) = maximalIdeal R)
    (h₀ : q₀.comap (algebraMap R B) = maximalIdeal R) :
    ¬ {q : PrimeSpectrum B | q.asIdeal.comap (algebraMap R B) = ⊥}.Subsingleton := by
  intro hsub
  let K := FractionRing R
  let D := K ⊗[R] B
  have hD : ∀ P : PrimeSpectrum D,
      (P.comap (algebraMap B D)).asIdeal.comap (algebraMap R B) = ⊥ := by
    intro P
    change Ideal.comap _ (Ideal.comap _ _) = ⊥
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R B D, IsScalarTower.algebraMap_eq R K D,
      ← Ideal.comap_comap, (Ideal.eq_bot_or_top _).resolve_right (Ideal.comap_ne_top _ P.2.ne_top)]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  have hsD : Subsingleton (PrimeSpectrum D) := ⟨fun P Q ↦
    PrimeSpectrum.localization_comap_injective D (Algebra.algebraMapSubmonoid B (nonZeroDivisors R))
      (hsub (hD P) (hD Q))⟩
  have hqf : Algebra.QuasiFinite K D :=
    Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.mpr fun _ ↦
      Set.subsingleton_of_subsingleton.finite
  have hfin : Module.Finite K D := .of_quasiFinite
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.exists_of_lt hlt
  have hinj : Function.Injective (algebraMap B D) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  have halg : IsAlgebraic R b := by
    have h1 : IsAlgebraic K (algebraMap B D b) := (Algebra.IsIntegral.isIntegral _).isAlgebraic
    have h2 : IsAlgebraic R (algebraMap B D b) := (IsFractionRing.isAlgebraic_iff R K D).mpr h1
    exact (isAlgebraic_algebraMap_iff hinj).mp h2
  obtain ⟨P, hP0, hP⟩ := halg
  have : Nonempty (NormalizedGCDMonoid R) := inferInstance
  let := Classical.choice this
  have hpp : Polynomial.aeval b P.primPart = 0 := by
    rw [P.eq_C_content_mul_primPart, map_mul, Polynomial.aeval_C, ← Algebra.smul_def] at hP
    have htf : Module.IsTorsionFree R B := inferInstance
    exact (smul_eq_zero.mp hP).resolve_left (mt Polynomial.content_eq_zero_iff.mp hP0)
  have := Ideal.comap_lt_comap_of_root_mem_sdiff (f := algebraMap R B) hlt.le ⟨hb₀, hb₁⟩
    (p := P.primPart) (fun h ↦ ?_) (by
      rw [← Polynomial.aeval_def, hpp]; exact zero_mem _)
  · rw [h₁, h₀] at this
    exact this.false
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    refine hϖ.not_isUnit (P.isPrimitive_primPart ϖ (Polynomial.C_dvd_iff_dvd_coeff _ _ |>.mpr ?_))
    intro n
    have h3 := congrArg (Polynomial.coeff · n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h3
    rwa [h₁, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h3

/-- Let `X` be flat and of finite type over a discrete valuation ring, with a special fibre of
positive dimension. Then every fibre has more than one point. -/
theorem not_subsingleton_fibre {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [Flat π] [LocallyOfFiniteType π]
    {x₀ x₁ : X} (hs : x₁ ⤳ x₀) (hne : x₁ ≠ x₀) (h₀ : π x₀ = closedPoint R)
    (h₁ : π x₁ = closedPoint R) (r : Spec (.of R)) : ¬ (π ⁻¹' {r}).Subsingleton := by
  intro hsub
  have hr : r ≠ closedPoint R := fun h ↦ hne (hsub (h₁.trans h.symm) (h₀.trans h.symm))
  have hr0 : r.asIdeal = ⊥ := by
    by_contra h
    exact hr (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (r.2.isMaximal h)))
  obtain ⟨B, i, hi, p₀, rfl⟩ : ∃ (B : CommRingCat.{u}) (i : Spec B ⟶ X), IsOpenImmersion i ∧
      x₀ ∈ Set.range i := by
    obtain ⟨a, z, rfl⟩ := X.affineCover.exists_eq x₀
    exact ⟨_, X.affineCover.f a, inferInstanceAs (IsOpenImmersion (X.affineCover.f a)), z, rfl⟩
  obtain ⟨p₁, rfl⟩ : x₁ ∈ Set.range i := hs.mem_open i.isOpenEmbedding.isOpen_range ⟨p₀, rfl⟩
  let φ : R →+* B := (Spec.preimage (i ≫ π)).hom
  let := φ.toAlgebra
  have hiπ : i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
    (Spec.map_preimage (i ≫ π)).symm
  have : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap R B))).mp (hiπ ▸ inferInstance)
  have : Module.Flat R B := RingHom.flat_algebraMap_iff.mp <|
    (HasRingHomProperty.Spec_iff (P := @Flat)
      (φ := CommRingCat.ofHom (algebraMap R B))).mp (hiπ ▸ inferInstance)
  have hπ (p : Spec B) : (π (i p)).asIdeal = p.asIdeal.comap (algebraMap R B) := by
    rw [← Scheme.Hom.comp_apply, hiπ]
    rfl
  have hle : p₁.asIdeal ≤ p₀.asIdeal :=
    (PrimeSpectrum.le_iff_specializes p₁ p₀).mpr
      (i.isOpenEmbedding.isInducing.specializes_iff.mp hs)
  have hlt : p₁.asIdeal < p₀.asIdeal :=
    lt_of_le_of_ne hle fun e ↦ hne (congrArg i (PrimeSpectrum.ext e))
  have : p₁.asIdeal.IsPrime := PrimeSpectrum.isPrime (R := B) p₁
  refine not_subsingleton_genericFibre hlt (by rw [← hπ, h₁]; rfl) (by rw [← hπ, h₀]; rfl) ?_
  intro p hp q hq
  refine i.isOpenEmbedding.injective (hsub (PrimeSpectrum.ext ?_) (PrimeSpectrum.ext ?_))
  · exact (hπ p).trans (hp.trans hr0.symm)
  · exact (hπ q).trans (hq.trans hr0.symm)

/-- No point of a fibre is isolated, for a base change of a flat family with geometrically connected
fibres over a discrete valuation ring whose special fibre has positive dimension. -/
theorem not_quasiFiniteAt {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X Y T : Scheme.{u}} {g : Y ⟶ X} {f : Y ⟶ T} {π : X ⟶ Spec (.of R)} {h : T ⟶ Spec (.of R)}
    (sq : IsPullback g f π h) [Flat π] [LocallyOfFiniteType π] [GeometricallyConnected π]
    {x₀ x₁ : X} (hs : x₁ ⤳ x₀) (hne : x₁ ≠ x₀) (h₀ : π x₀ = closedPoint R)
    (h₁ : π x₁ = closedPoint R) (y : Y) : ¬ f.QuasiFiniteAt y := by
  intro hy
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback sq ‹_›
  have : GeometricallyConnected f := MorphismProperty.of_isPullback sq ‹_›
  have hc := hy.isClopen_singleton_asFiber
  have huniv := hc.eq_univ (Set.singleton_nonempty _)
  refine not_subsingleton_fibre π hs hne h₀ h₁ (h (f y)) fun x hx x' hx' ↦ ?_
  have key (x : X) (hx : π x = h (f y)) : x = g y := by
    obtain ⟨y', rfl, hy'⟩ := Scheme.exists_preimage_of_isPullback sq x (f y) hx
    congr 1
    let w := (f.fiberHomeo (f y)).symm ⟨y', hy'⟩
    have hw : w = f.asFiber y := by
      have : w ∈ ({f.asFiber y} : Set _) := huniv ▸ Set.mem_univ w
      exact this
    have := (f.fiberHomeo (f y)).symm.injective hw
    exact congrArg Subtype.val this
  rw [key x hx, key x' hx']

end DVR

section Locus

/-- For a proper `q : Z → T` and an open `O ⊆ Z`, the points `t` of `T` over which `Z_t` is finite
and contained in `O` form an open set: it is the complement of the image of the closed set of points
that are not in `O` or not isolated in their fibre. -/
theorem exists_opens_mem_iff {Z T : Scheme.{u}} (q : Z ⟶ T) [IsProper q] (O : Z.Opens) :
    ∃ V : T.Opens, ∀ t, t ∈ V ↔
      IsFinite (q.fiberToSpecResidueField t) ∧ ∀ z, q z = t → z ∈ O := by
  let W : Z.Opens := q.quasiFiniteLocus ⊓ O
  refine ⟨⟨(q '' (W : Set Z)ᶜ)ᶜ, (q.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩,
    fun t ↦ ?_⟩
  have h1 : t ∈ (q '' (W : Set Z)ᶜ)ᶜ ↔ ∀ z, q z = t → q.QuasiFiniteAt z ∧ z ∈ O := by
    constructor
    · intro h z hz
      by_contra hcon
      exact h ⟨z, hcon, hz⟩
    · rintro h ⟨z, hz, rfl⟩
      exact hz (h z rfl)
  refine h1.trans ⟨fun h ↦ ⟨?_, fun z hz ↦ (h z hz).2⟩, fun h z hz ↦ ⟨?_, h.2 z hz⟩⟩
  · have hdisc : DiscreteTopology (q.fiber t) := by
      refine discreteTopology_iff_isOpen_singleton.mpr fun w ↦ ?_
      obtain ⟨⟨z, hz⟩, rfl⟩ := (q.fiberHomeo t).symm.surjective w
      obtain rfl : q z = t := hz
      exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp (h z rfl).1
    have : IsProper (q.fiberToSpecResidueField t) :=
      inferInstanceAs (IsProper (pullback.snd q (T.fromSpecResidueField t)))
    have : LocallyQuasiFinite (q.fiberToSpecResidueField t) :=
      locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
        ⟨inferInstance⟩
    exact .of_isProper_of_locallyQuasiFinite _
  · have := h.1
    subst hz
    have : DiscreteTopology (q.fiber (q z)) := by
      have : IsLocallyArtinian (q.fiber (q z)) :=
        .of_locallyQuasiFinite (q.fiberToSpecResidueField (q z))
      infer_instance
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- A surjection with kernel `(s)` identifies its target with the quotient by `s`. -/
theorem exists_quotient_equiv {L M : Type u} [CommRing L] [CommRing M] {ψ : L →+* M}
    (hψ : Function.Surjective ψ) {s : L} (hk : RingHom.ker ψ = Ideal.span {s}) :
    ∃ e : (L ⧸ Ideal.span {s}) ≃+* M, (e : (L ⧸ Ideal.span {s}) →+* M).comp
      (Ideal.Quotient.mk (Ideal.span {s})) = ψ :=
  ⟨(Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hψ),
    RingHom.ext fun _ ↦ rfl⟩

/-- Let `Y → T` be a base change of a flat family of curves over a discrete valuation ring, with
geometrically connected and geometrically reduced fibres. If the zero scheme `Z` of `σ` on `Y` is
quasi-finite over `T`, then `σ` is a non-zero-divisor in every local ring and `Z` is flat over
`T`. -/
theorem isRegular_and_flat_of_locallyQuasiFinite {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {X Y T Z : Scheme.{u}} {g : Y ⟶ X} {f : Y ⟶ T}
    {π : X ⟶ Spec (.of R)} {h : T ⟶ Spec (.of R)} (sq : IsPullback g f π h) [Flat π]
    [LocallyOfFiniteType π] [GeometricallyConnected π] [GeometricallyReduced π]
    {x₀ x₁ : X} (hs : x₁ ⤳ x₀) (hne : x₁ ≠ x₀) (h₀ : π x₀ = closedPoint R)
    (h₁ : π x₁ = closedPoint R) {i : Z ⟶ Y} {σ : Y.Raw} (hi : i.IsHypersurface σ)
    [LocallyQuasiFinite (i ≫ f)] :
    (∀ y, IsRegular (σ y)) ∧ Flat (i ≫ f) := by
  have := hi.closed
  have key (z : Z) : IsRegular (σ (i z)) ∧ ((i ≫ f).stalkMap z).hom.Flat := by
    let s : Y.presheaf.stalk (i z) := σ (i z)
    let φ : T.presheaf.stalk (f (i z)) →+* Y.presheaf.stalk (i z) := (f.stalkMap (i z)).hom
    obtain ⟨e, he⟩ := exists_quotient_equiv (ψ := (i.stalkMap z).hom) (s := s)
      (SurjectiveOnStalks.stalkMap_surjective i z) ((i.stalk_ker z).symm.trans (hi.stalk _))
    have he₁ : ((i ≫ f).stalkMap z).hom =
        (e : _ →+* _).comp ((Ideal.Quotient.mk (Ideal.span {s})).comp φ) := by
      rw [← RingHom.comp_assoc, he, Scheme.Hom.stalkMap_comp]
      rfl
    have he₂ : (Ideal.Quotient.mk (Ideal.span {s})).comp φ =
        (e.symm : _ →+* _).comp ((i ≫ f).stalkMap z).hom :=
      RingHom.ext fun x ↦
        (e.symm_apply_apply _).symm.trans (congrArg e.symm congr($he₁ x)).symm
    have hq : ((Ideal.Quotient.mk (Ideal.span {s})).comp φ).QuasiFinite := by
      rw [he₂]
      exact (RingHom.QuasiFinite.of_finite e.symm.finite).comp ((i ≫ f).quasiFiniteAt z)
    have := (regular_and_flat_or_quasiFiniteAt sq (i z) s hq).resolve_right
      (not_quasiFiniteAt sq hs hne h₀ h₁ _)
    refine ⟨isLeftRegular_iff_isRegular.mp this.1, ?_⟩
    rw [he₁]
    exact this.2.comp (RingHom.Flat.of_bijective e.bijective)
  refine ⟨fun y ↦ ?_, .of_stalkMap _ fun z ↦ (key z).2⟩
  by_cases hy : IsUnit (σ y)
  · exact hy.isRegular
  · obtain ⟨z, rfl⟩ := (hi.mem_range_iff y).mpr hy
    exact (key z).1

open _root_.OAI.NumberTheory.Transcendence in
/-- The cohomology of the structure sheaf of a fibre has the same dimension after base change. -/
theorem h_fiber_of_isPullback {Z Z' T T' : Scheme.{0}} {q : Z ⟶ T} {u : T' ⟶ T} {a : Z' ⟶ Z}
    {q' : Z' ⟶ T'} (sq : IsPullback a q' q u) [IsProper q] (t : T') (n : ℤ) :
    (RingSh.free (q'.fiber t).𝒪 Unit).h (k := T'.residueField t) (q'.fiberToSpecResidueField t) n =
      (RingSh.free (q.fiber (u t)).𝒪 Unit).h (k := T.residueField (u t))
        (q.fiberToSpecResidueField (u t)) n := by
  have : IsProper (pullback.snd q (T.fromSpecResidueField (u t))) := inferInstance
  have : CompactSpace ↥(pullback q (T.fromSpecResidueField (u t))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q (T.fromSpecResidueField (u t)))
  have : QuasiSeparatedSpace ↥(pullback q (T.fromSpecResidueField (u t))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd q (T.fromSpecResidueField (u t)))
  let b : q'.fiber t ⟶ q.fiber (u t) := pullback.map q' (T'.fromSpecResidueField t) q
    (T.fromSpecResidueField (u t)) a (Spec.map (u.residueFieldMap t)) u sq.w.symm (by simp)
  exact ((ModSh.pbFree Unit b).h_eq (k := T'.residueField t) _ n).symm.trans
    (ModSh.h_pb (k := T.residueField (u t)) (K := T'.residueField t)
      (σ := (u.residueFieldMap t).hom) (isPullback_fiberToSpecResidueField_of_isPullback sq t)
      (RingSh.vb_free _ Unit).qc n)

end Locus

end SectionConjecture.Standard.FibrewiseCartier
