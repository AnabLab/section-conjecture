import SectionConjecture.PartI.AbelPushforward

/-!
# Normalized Abel points from the pole divisor of a function

Let `X/K` be a curve with generic point `η : Spec E → X` (so `E = K(X)`), `𝒥` a coherent system
of Abel–Jacobi maps for `X` (`SmoothProjCurve.AbelJacobiSystem`), `k/K` algebraically closed and
`L = Frac(k ⊗_K E)` the function field of `X_k`. Over `k` the places `R` of `L` are the points
`z_R ∈ X(k)`, by their centres (`ConstantExtension.tensorCentre`). An embedding `ι : E → k` over `K`
gives the point `η_ι ∈ X(k)`.

For a function `x ∈ E^×`, let `D = Σ_R n_R R` be the pole divisor of `1 ⊗ x` in `L`. The
*normalized Abel point* of `(ι, x)` is
`normalizedAbel 𝒥 η hL ι x = Σ_R n_R · AJ_{z_R}(η_ι) ∈ J(k)`,
the sum of the Abel–Jacobi values of `η_ι` based at the poles of `x`. In divisor terms it is the
class of `deg(D)·η_ι − D`. This is the normalized Abel point of cuttest.tex (`eq:mv`) with the
canonical divisor replaced by the pole divisor of a function on the base curve: it is defined at
the generic point of every finite cover of `X` at once, and it is compatible with the norm along
finite maps, because the pole divisor of `x` on a cover is the conorm of its pole divisor on `X`
(TauCeti's `Divisor.conorm_poles`). No canonical divisor, Riemann–Hurwitz formula or Abel's
theorem is needed.

* `normalizedAbel`: the definition;
* `exists_normalizedAbel_eq`: for `x` transcendental over `K`, the point is a nonzero multiple
  `-deg(D)` of the generic Abel value at a point defined over `K̄`, up to a point of `J(K̄)`;
* `map_normalizedAbel`: it is fixed by every `σ ∈ Aut(k/K)` fixing `ι(E)` (proved);
* `homPoint_pushforward_normalizedAbel`: the pushforward along a finite map `π : Y → X`
  compatible with the generic points sends the point of `Y` to `[K(Y) : K(X)]` times the point
  of `X` (proved from `PartI/AbelPushforward.lean`).

In the proof of Theorem 7.5 (cuttest.tex l.64–70) they give the generic values of the levels of
the tower of covers `C_n → X`, with `x` one fixed nonconstant function on the base curve `X`:
the first makes them Abel values of the required shape, the second makes them rational over the
field of definition, and the third relates the levels through the transition maps `C_m → C_n`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension
open scoped TensorProduct

section AlgebraicPoints

variable {K k : Type} [Field K] [Field k] [Algebra K k]

/-- An element of `k` algebraic over `K` lies in the image of every `K`-embedding `K̄ → k`, an
algebraically closed subfield of `k`. -/
theorem mem_range_of_isAlgebraic (κ : AlgebraicClosure K →ₐ[K] k) {a : k}
    (ha : IsAlgebraic K a) : a ∈ κ.range := by
  let F := κ.fieldRange
  have : IsAlgClosed F :=
    IsAlgClosed.of_ringEquiv _ _ (AlgEquiv.ofInjectiveField κ).toRingEquiv
  have hi : IsIntegral F a := (ha.tower_top (K := K) F).isIntegral
  obtain ⟨b, hb⟩ := minpoly.mem_range_of_degree_eq_one F a
    (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hi))
  obtain ⟨c, hc⟩ := b.property
  exact ⟨c, hc.trans hb⟩

/-- A `K`-algebra map `φ : A → k` with values algebraic over `K` factors through every
`K`-embedding `κ : K̄ → k`. -/
theorem exists_comp_eq_of_isAlgebraic (κ : AlgebraicClosure K →ₐ[K] k) {A : Type} [CommRing A]
    [Algebra K A] (φ : A →ₐ[K] k) (hφ : ∀ a, IsAlgebraic K (φ a)) :
    ∃ ψ : A →ₐ[K] AlgebraicClosure K, κ.comp ψ = φ := by
  let e := AlgEquiv.ofInjective κ κ.injective
  refine ⟨e.symm.toAlgHom.comp (φ.codRestrict κ.range fun a ↦ mem_range_of_isAlgebraic κ (hφ a)),
    AlgHom.ext fun a ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨φ a, mem_range_of_isAlgebraic κ (hφ a)⟩)

/-- A `k`-point of a `K`-scheme `X` locally of finite type whose image is a closed point factors
through `Spec κ : Spec k → Spec K̄`, for every `K`-embedding `κ : K̄ → k`. In an affine chart
`Spec A` around the image, the point is a `K`-algebra map `A → k` with maximal kernel, so its
values are algebraic over `K` (Zariski's lemma). -/
theorem exists_eq_specMap_comp_of_isClosed {X : Over (Spec (.of K))} [LocallyOfFiniteType X.hom]
    (κ : AlgebraicClosure K →ₐ[K] k) (z : spec K k ⟶ X)
    (hz : IsClosed {z.left (IsLocalRing.closedPoint k)}) :
    ∃ q : spec K (AlgebraicClosure K) ⟶ X, z = specMap κ ≫ q := by
  obtain ⟨A, _, _, i, φ, _, hφ⟩ := SAV.point_in_patch z
  have : Algebra.FiniteType K A := SAV.finiteType_patch i
  let p : PrimeSpectrum A := (specMap φ).left (IsLocalRing.closedPoint k)
  have hp : i.left p = z.left (IsLocalRing.closedPoint k) := by
    rw [← hφ]
    rfl
  have hpc : IsClosed ({p} : Set (PrimeSpectrum A)) := by
    have he : i.left ⁻¹' {z.left (IsLocalRing.closedPoint k)} = {p} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ i.left.isOpenEmbedding.injective (h.trans hp.symm), fun h ↦ h ▸ hp⟩
    have h := hz.preimage i.left.continuous
    rw [he] at h
    exact h
  have hker : p.asIdeal = RingHom.ker φ := by
    change Ideal.comap φ.toRingHom (IsLocalRing.maximalIdeal k) = _
    rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]
    rfl
  have hmax : (RingHom.ker φ).IsMaximal :=
    hker ▸ (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hpc
  let : Field (A ⧸ RingHom.ker φ) := Ideal.Quotient.field _
  have : Algebra.FiniteType K (A ⧸ RingHom.ker φ) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K _) (Ideal.Quotient.mkₐ_surjective K _)
  have : Module.Finite K (A ⧸ RingHom.ker φ) := finite_of_finite_type_of_isJacobsonRing K _
  have halg (a : A) : IsAlgebraic K (φ a) := by
    have h := (Algebra.IsAlgebraic.isAlgebraic (R := K)
      (Ideal.Quotient.mk (RingHom.ker φ) a)).algHom (Ideal.kerLiftAlg φ)
    rwa [Ideal.kerLiftAlg_mk] at h
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_isAlgebraic κ φ halg
  exact ⟨specMap ψ ≫ i, by rw [← hφ, ← hψ, specMap_comp, Category.assoc]⟩

end AlgebraicPoints

section AbelValues

variable {K F F' : Type} [Field K] [Field F] [Algebra K F] [Field F'] [Algebra K F']
  {X : SmoothProjCurve K}

/-- A point of `X_{F'}` along `i : F → F'` is the point along the identity, moved by the
projection `X_{F'} → X_F` over `Spec i`. -/
theorem baseChangePoint_eq_id_comp_baseChangeProj (i : F →ₐ[K] F')
    (w : spec K F' ⟶ X.toOver) :
    baseChangePoint i w =
      baseChangePoint (AlgHom.id K F') w ≫ SmoothProjCurve.baseChangeProj X.toOver i := by
  apply Limits.pullback.hom_ext
  · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, Limits.pullback.map,
      Category.assoc, Limits.pullback.lift_fst, Category.comp_id]
  · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, Limits.pullback.map,
      Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, specMap_id,
      Over.id_left]
    rfl

/-- **Base change of Abel–Jacobi values** along a `K`-algebra map `i : F → F'` of fields: the
value along `i` of the map over `F` based at `q ∈ X(F)` is the value along the identity of the
map over `F'` based at the image `i(q) ∈ X(F')` (`abelJacobi_baseChange`). -/
theorem abelValue_abelJacobi_baseChange_field (𝒥 : X.AbelJacobiSystem) (i : F →ₐ[K] F')
    (q : spec K F ⟶ X.toOver) (w : spec K F' ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F (X.rationalPointOfSpec q)) i w =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F' (X.rationalPointOfSpec (specMap i ≫ q)))
        (AlgHom.id K F') w := by
  have hy : (X.rationalPointOfSpec (specMap i ≫ q)).left ≫
      SmoothProjCurve.baseChangeProj X.toOver i =
        Spec.map (CommRingCat.ofHom i.toRingHom) ≫ (X.rationalPointOfSpec q).left := by
    rw [SmoothProjCurve.rationalPointOfSpec_left, SmoothProjCurve.rationalPointOfSpec_left,
      ← baseChangePoint_eq_id_comp_baseChangeProj]
    apply Limits.pullback.hom_ext
    · simp only [baseChangePoint, Category.assoc, Limits.pullback.lift_fst, Over.comp_left]
      rfl
    · simp only [baseChangePoint, Category.assoc, Limits.pullback.lift_snd, specMap_id,
        Over.id_left]
      rfl
  have h := 𝒥.abelJacobi_baseChange F F' i _ _ hy
  apply congrArg Additive.ofMul
  ext1
  simp only [baseChangeValue, Over.homMk_left]
  rw [baseChangePoint_eq_id_comp_baseChangeProj, Category.assoc]
  exact congrArg (baseChangePoint (AlgHom.id K F') w ≫ ·) h

/-- `i : F → F'` moves the Abel–Jacobi value `AJ_q(w)` of points over `F` to the value
`AJ_{i(q)}(i(w))` over `F'`. -/
theorem map_abelValue_abelJacobi (𝒥 : X.AbelJacobiSystem) (i : F →ₐ[K] F')
    (q w : spec K F ⟶ X.toOver) :
    (ofTC 𝒥.J).map i
        (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F (X.rationalPointOfSpec q)) (AlgHom.id K F) w) =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F' (X.rationalPointOfSpec (specMap i ≫ q)))
        (AlgHom.id K F') (specMap i ≫ w) :=
  (map_abelValue (ofTC 𝒥.J) _ (AlgHom.id K F) i i (AlgHom.comp_id i) w).trans
    (abelValue_abelJacobi_baseChange_field 𝒥 i q _)

/-- Exchanging the base point and the argument negates an Abel–Jacobi value:
`AJ_q(w) = -AJ_w(q)` (`abelJacobi_translate`). -/
theorem abelValue_abelJacobi_swap (𝒥 : X.AbelJacobiSystem) (q w : spec K F ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F (X.rationalPointOfSpec q)) (AlgHom.id K F) w =
      -abelValue (ofTC 𝒥.J) (𝒥.abelJacobi F (X.rationalPointOfSpec w)) (AlgHom.id K F) q := by
  have h₀ := abelValue_abelJacobi_translate 𝒥 w w w
  rw [sub_self] at h₀
  rw [abelValue_abelJacobi_translate 𝒥 w q w, h₀, zero_sub]

end AbelValues

section AbelSums

variable {k F : Type} [Field k] [Field F] [Algebra k F] {B B' : Type*} [AddCommGroup B]
  [AddCommGroup B']

/-- An Abel sum only depends on the values at the places in the support of the divisor. -/
theorem abelSum_congr {α β : TauCeti.Place k F → B} {D : TauCeti.Divisor k F}
    (h : ∀ R ∈ D.support, α R = β R) : abelSum α D = abelSum β D := by
  simp only [abelSum, Finsupp.liftAddHom_apply]
  exact Finsupp.sum_congr fun R hR ↦ by rw [h R hR]

/-- The Abel sum of `R ↦ c - s(β(R))` is `deg(D) • c - s(Σ_R n_R β(R))`, when every place has
degree one. -/
theorem abelSum_sub_map (hdeg : ∀ R : TauCeti.Place k F, R.degree = 1) (c : B) (s : B' →+ B)
    (β : TauCeti.Place k F → B') (D : TauCeti.Divisor k F) :
    abelSum (fun R ↦ c - s (β R)) D = TauCeti.Divisor.degree D • c - s (abelSum β D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE =>
    rw [map_add, map_add, hD, hE, map_add, map_add, add_smul]
    abel
  | single P n =>
    rw [abelSum_single, abelSum_single, TauCeti.Divisor.degree_single, hdeg, Nat.cast_one,
      mul_one, map_zsmul, smul_sub]

end AbelSums

section Definition

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- The Abel–Jacobi value of `η_ι = η ∘ Spec ι ∈ X(k)` based at the centre of a place `R` of
`L = Frac(k ⊗_K E)`. -/
def placeAbel [IsAlgClosed k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k)
    (R : TauCeti.Place k L) : (ofTC 𝒥.J).Point k :=
  abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (tensorCentre η hL R)))
    (AlgHom.id K k) (specMap ι ≫ η)

omit [IsFractionRing (k ⊗[K] E) L] in
/-- The valuative lift of the generic point at a place `R` of `L = Frac(k ⊗_K E)`, projected to
`X`: a morphism `Spec 𝒪_R → X` extending `Spec L → Spec E → X` (along `1 ⊗ - : E → L`) whose
closed point goes to the image of the centre of `R`. -/
theorem exists_lift_tensorCentre [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) :
    ∃ l : Spec (.of R.integers) ⟶ X.toOver.left,
      Spec.map (CommRingCat.ofHom (algebraMap R.integers L)) ≫ l =
        Spec.map (CommRingCat.ofHom (inc (K := K) k L)) ≫ η.left ∧
      l (IsLocalRing.closedPoint R.integers) =
        (tensorCentre η hL R).left (IsLocalRing.closedPoint k) := by
  obtain ⟨l, hl, hc⟩ := tensorCentre_realizes η hL R
  refine ⟨l ≫ Limits.pullback.fst X.toOver.hom (spec K k).hom, ?_, ?_⟩
  · rw [← Category.assoc, hl]
    change (tensorGenericPoint (k := k) (L := L) η).left ≫
      Limits.pullback.fst X.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) = _
    simp only [tensorGenericPoint, Over.homMk_left, tensorToBaseChange, Over.pullback_map_left,
      Category.assoc, Limits.pullback.lift_fst, SAV.spec, Over.mk_hom,
      Limits.pullbackSymmetry_hom_comp_fst_assoc, pullbackSpecIso_inv_snd_assoc]
    rw [← Spec.map_comp_assoc]
    rfl
  · have h : (X.rationalPointOfSpec (tensorCentre η hL R)).left ≫
        Limits.pullback.fst X.toOver.hom (spec K k).hom = (tensorCentre η hL R).left := by
      rw [SmoothProjCurve.rationalPointOfSpec_left, baseChangePoint]
      exact Limits.pullback.lift_fst _ _ _
    rw [← h]
    exact congrArg (Limits.pullback.fst X.toOver.hom (spec K k).hom) hc

omit [IsFractionRing (k ⊗[K] E) L] in
/-- **The centres of the poles are closed points.** If `1 ⊗ y` has a pole at a place `R` of
`L = Frac(k ⊗_K E)`, the centre of `R` lies over a closed point of `X`. Otherwise it lies over the
generic point, the lift `Spec 𝒪_R → X` factors through the generic point `Spec E → X`, and `𝒪_R`
contains `1 ⊗ E`. -/
theorem isClosed_tensorCentre [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hflat : Flat η.left) (hmono : Mono η.left)
    (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) {y : E}
    (hR : R.ord (inc (K := K) k L y) < 0) :
    IsClosed {(tensorCentre η hL R).left (IsLocalRing.closedPoint k)} := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨l, hl, hc⟩ := exists_lift_tensorCentre η hL R
  set P := (tensorCentre η hL R).left (IsLocalRing.closedPoint k)
  have hne : P ≠ genericPoint X.toOver.left := by
    intro hgen
    have hfac : ∃ u : X.toOver.left.presheaf.stalk (l (IsLocalRing.closedPoint R.integers)) ⟶
        CommRingCat.of R.integers,
        Spec.map u ≫ X.toOver.left.fromSpecStalk (l (IsLocalRing.closedPoint R.integers)) = l :=
      ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk l⟩
    rw [hc, hgen] at hfac
    obtain ⟨u, hu⟩ := hfac
    have := hflat
    have := hmono
    obtain ⟨v, hv, hve⟩ := SmoothProjCurve.exists_stalk_spec_map η.left
    have hring : u ≫ CommRingCat.ofHom (algebraMap R.integers L) =
        v ≫ CommRingCat.ofHom (inc (K := K) k L) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp]
      apply (cancel_mono (X.toOver.left.fromSpecStalk (genericPoint X.toOver.left))).mp
      rw [Category.assoc, Category.assoc, hu, hve, hl]
    obtain ⟨w, hw⟩ := (isIso_SpecMap_iff.mp hv).2 y
    have hmem : inc (K := K) k L y ∈ R.integers := by
      have h := congrArg (fun f ↦ f.hom w) hring
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
      rw [← hw, ← h]
      exact (u.hom w).property
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg] at hmem
    omega
  have hdim (x : X.toOver.left) : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  refine TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim ?_
  refine le_antisymm (hdim P) (Order.one_le_iff_ne_zero.mpr fun hzero ↦ hne ?_)
  have hs : genericPoint X.toOver.left ⤳ P := genericPoint_specializes P
  exact (Specializes.antisymm ((Order.coheight_eq_zero.mp hzero) hs) hs).eq

omit [IsFractionRing (k ⊗[K] E) L] in
/-- **The centres of the poles are defined over `K̄`.** If `1 ⊗ y` has a pole at a place `R` of
`L = Frac(k ⊗_K E)`, the centre `z_R ∈ X(k)` of `R` is `κ ∘ q_R` for a point `q_R ∈ X(K̄)`, for
every `K`-embedding `κ : K̄ → k`: it lies over a closed point of `X` (`isClosed_tensorCentre`). -/
theorem exists_tensorCentre_eq_specMap_comp [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hflat : Flat η.left) (hmono : Mono η.left)
    (hL : TauCeti.IsFunctionField k L) (κ : AlgebraicClosure K →ₐ[K] k) (R : TauCeti.Place k L)
    {y : E} (hR : R.ord (inc (K := K) k L y) < 0) :
    ∃ q : spec K (AlgebraicClosure K) ⟶ X.toOver, tensorCentre η hL R = specMap κ ≫ q :=
  exists_eq_specMap_comp_of_isClosed κ _ (isClosed_tensorCentre η hflat hmono hL R hR)

/-- `1 ⊗ y ∈ L` is transcendental over an algebraically closed `k` if `y` is transcendental over
`K`. Otherwise `1 ⊗ y = a ⊗ 1` for some `a ∈ k`, and a `K`-linear form on `k` sending `1` to `1`
gives `y ∈ K`. -/
theorem inc_transcendental_of_isAlgClosed [IsAlgClosed k] {y : E} (hy : Transcendental K y) :
    Transcendental k (inc (K := K) k L y) := by
  intro ha
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k (inc (K := K) k L y)
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))
  rw [IsScalarTower.algebraMap_apply k (k ⊗[K] E) L] at ha
  have he : a ⊗ₜ[K] (1 : E) = (1 : k) ⊗ₜ[K] y := IsFractionRing.injective (k ⊗[K] E) L ha
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : k) ≠ 0)
  have hc := congrArg (fun t ↦ TensorProduct.lid K E (φ.rTensor E t)) he
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hφ, one_smul] at hc
  rw [← Algebra.algebraMap_eq_smul_one] at hc
  exact hy (hc ▸ isAlgebraic_algebraMap (R := K) (φ a))

/-- **The normalized Abel point of `(ι, x)`.** For `x ∈ E^×` with pole divisor
`D = Σ_R n_R R` of `1 ⊗ x` in `L = Frac(k ⊗_K E)`, the sum `Σ_R n_R · AJ_{z_R}(η_ι)` of the
Abel–Jacobi values of `η_ι` based at the poles `z_R ∈ X(k)` of `x`: the class of
`deg(D)·η_ι − D` in `J(k)`. -/
def normalizedAbel [IsAlgClosed k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k) (x : Eˣ) :
    (ofTC 𝒥.J).Point k :=
  abelSum (placeAbel 𝒥 η hL ι)
    (TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x))

/-- **Shape of the normalized Abel point.** For `x ∈ E` transcendental over `K`, the normalized
Abel point is `m` times the generic Abel value at a point of `X` defined over `K̄`, up to a point
of `J(K̄)`, with `m = -deg(D) ≠ 0`.

The poles of `1 ⊗ x` lie over the poles of `x` on `X`, which are closed points, so their centres
are defined over the algebraic closure `κ(K̄) ⊆ k` of `K` in `k`: `z_R = κ ∘ q_R`. By
`abelValue_abelJacobi_translate`, `AJ_{z_R}(η_ι) = -AJ_{η_ι}(z_R)`, and
`AJ_{η_ι}(κ q_R) = AJ_{η_ι}(κ q_{R₀}) + κ(AJ_{q_{R₀}}(q_R))` for a fixed pole `R₀`; the value
`AJ_{η_ι}(w)` is the generic Abel value along `ι` (`abelJacobi_baseChange`). The degree of `D`
is `[L : k(x)] > 0` (TauCeti's `Divisor.degree_poles`), since `x` stays transcendental over `k`.

Needs further decomposition: the centres of the poles are defined over `K̄`, and the formal
computation with the Abel–Jacobi system. -/
theorem exists_normalizedAbel_eq [IsAlgClosed k] {X : SmoothProjCurve K}
    (𝒥 : X.AbelJacobiSystem) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k) (x : Eˣ)
    (hx : Transcendental K (x : E)) :
    ∃ (m : ℤ) (_ : m ≠ 0) (q : spec K (AlgebraicClosure K) ⟶ X.toOver)
      (κ : AlgebraicClosure K →ₐ[K] k) (t : (ofTC 𝒥.J).Point (AlgebraicClosure K)),
      normalizedAbel 𝒥 η hL ι x =
        m • abelValue (ofTC 𝒥.J) (𝒥.genericAbel η) ι (specMap κ ≫ q) + (ofTC 𝒥.J).map κ t := by
  set D := TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x) with hD
  let κ : AlgebraicClosure K →ₐ[K] k := IsAlgClosed.lift
  have htr : Transcendental k (inc (K := K) k L (x : E)) := inc_transcendental_of_isAlgClosed hx
  have hdeg : TauCeti.Divisor.degree D ≠ 0 := by
    have : FiniteDimensional
        (IntermediateField.adjoin k {((Units.map (inc (K := K) k L).toMonoidHom x : Lˣ) : L)}) L :=
      hL.finiteDimensional_adjoin htr
    rw [hD, TauCeti.Divisor.degree_poles hL (Units.map (inc (K := K) k L).toMonoidHom x) htr]
    exact_mod_cast Module.finrank_pos.ne'
  have hpole (R : TauCeti.Place k L) (hR : R ∈ D.support) :
      ∃ q : spec K (AlgebraicClosure K) ⟶ X.toOver, tensorCentre η hL R = specMap κ ≫ q :=
    exists_tensorCentre_eq_specMap_comp η hflat hmono hL κ R
      ((TauCeti.Divisor.mem_support_poles_iff hL).mp hR)
  obtain ⟨R₀, hR₀⟩ : D.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hdeg (by rw [h, map_zero])
  obtain ⟨q, -⟩ := hpole R₀ hR₀
  have hpole' (R : TauCeti.Place k L) : ∃ q' : spec K (AlgebraicClosure K) ⟶ X.toOver,
      R ∈ D.support → tensorCentre η hL R = specMap κ ≫ q' := by
    by_cases hR : R ∈ D.support
    · obtain ⟨q', hq'⟩ := hpole R hR
      exact ⟨q', fun _ ↦ hq'⟩
    · exact ⟨q, fun h ↦ absurd h hR⟩
  choose qf hqf using hpole'
  let β := fun R ↦ abelValue (ofTC 𝒥.J)
    (𝒥.abelJacobi (AlgebraicClosure K) (X.rationalPointOfSpec q))
    (AlgHom.id K (AlgebraicClosure K)) (qf R)
  set G := abelValue (ofTC 𝒥.J) (𝒥.genericAbel η) ι (specMap κ ≫ q)
  refine ⟨-TauCeti.Divisor.degree D, neg_ne_zero.mpr hdeg, q, κ, -abelSum β D, ?_⟩
  have hG : G = abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (specMap ι ≫ η)))
      (AlgHom.id K k) (specMap κ ≫ q) :=
    abelValue_abelJacobi_baseChange_field 𝒥 ι η _
  have hplace (R : TauCeti.Place k L) (hR : R ∈ D.support) :
      placeAbel 𝒥 η hL ι R = -G - (ofTC 𝒥.J).map κ (β R) := by
    rw [placeAbel, abelValue_abelJacobi_translate 𝒥 (specMap κ ≫ q) (tensorCentre η hL R),
      hqf R hR, abelValue_abelJacobi_swap 𝒥 (specMap κ ≫ q) (specMap ι ≫ η), ← hG,
      ← map_abelValue_abelJacobi]
  rw [normalizedAbel, ← hD, abelSum_congr hplace,
    abelSum_sub_map (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL), map_neg,
    neg_smul, smul_neg, sub_eq_add_neg]

/-- Moving the base point by `σ ∈ Aut(k/K)` moves an Abel–Jacobi value of a `σ`-fixed point by
`σ`: `AJ_{σ(z)}(w) = σ(AJ_z(w))` when `σ(w) = w`. -/
theorem abelValue_specMap_basePoint {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (σ : k ≃ₐ[K] k) (z w : spec K k ⟶ X.toOver) (hw : specMap σ.toAlgHom ≫ w = w) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (specMap σ.toAlgHom ≫ z)))
        (AlgHom.id K k) w =
      (ofTC 𝒥.J).map σ.toAlgHom
        (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec z)) (AlgHom.id K k) w) := by
  have h₁ := abelValue_abelJacobi_translate 𝒥 z (specMap σ.toAlgHom ≫ z) w
  have h₂ := abelValue_specMap 𝒥 σ z w
  rw [hw] at h₂
  rw [h₁, sub_eq_iff_eq_add]
  exact h₂

/-- The pole divisor of `1 ⊗ x` is fixed by the action of `σ ∈ Aut(k/K)` on `L`. -/
theorem transport_poles_inc [IsAlgClosed k] (hL : TauCeti.IsFunctionField k L) (σ : k ≃ₐ[K] k)
    (x : Eˣ) :
    transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
        (extendConstants_algebraMap_const σ)
        (TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x)) =
      TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x) := by
  set u := Units.map (inc (K := K) k L).toMonoidHom x
  have hu : Units.map (extendConstants (E := E) (L := L) σ : L →* L) u = u :=
    Units.ext (extendConstants_inc (K := K) σ (x : E))
  have hp := transport_principal σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
    (extendConstants_algebraMap_const σ) hL u
  rw [hu] at hp
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun R ↦ ?_
  have hR := congrArg (fun D : TauCeti.Divisor k L ↦ D.coeff R) hp
  simp only [coeff_transport, TauCeti.Divisor.coeff_principal] at hR
  rw [coeff_transport, TauCeti.Divisor.coeff_poles, TauCeti.Divisor.coeff_poles, hR]

/-- **Rationality of the normalized Abel point.** Every `σ ∈ Aut(k/K)` fixing `ι(E)` fixes the
normalized Abel point of `(ι, x)`: `σ` permutes the poles of `1 ⊗ x` and moves their centres by
`σ` (`tensorCentre_transport`), and it fixes `η_ι`. -/
theorem map_normalizedAbel [IsAlgClosed k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k) (x : Eˣ)
    (σ : k ≃ₐ[K] k) (hσ : σ.toAlgHom.comp ι = ι) :
    (ofTC 𝒥.J).map σ.toAlgHom (normalizedAbel 𝒥 η hL ι x) = normalizedAbel 𝒥 η hL ι x := by
  have hw : specMap σ.toAlgHom ≫ specMap ι ≫ η = specMap ι ≫ η := by
    rw [← Category.assoc, ← specMap_comp, hσ]
  have hs : ∀ R, placeAbel 𝒥 η hL ι (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
      (extendConstants (E := E) (L := L) σ) (extendConstants_algebraMap_const σ) R) =
        (ofTC 𝒥.J).map σ.toAlgHom (placeAbel 𝒥 η hL ι R) := by
    intro R
    unfold placeAbel
    rw [tensorCentre_transport η hL σ R]
    exact abelValue_specMap_basePoint 𝒥 σ _ _ hw
  unfold normalizedAbel
  rw [← abelSum_transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
    (extendConstants_algebraMap_const σ) _ _ hs, transport_poles_inc]

end Definition

section Pushforward

variable {K k : Type} [Field K] [Field k] [Algebra K k]

/-- **Norm compatibility of normalized Abel points.** Let `π : Y → X` be a map of curves over a
perfect field `K` that is compatible with generic points `η_Y : Spec K(Y) → Y` and
`η_X : Spec K(X) → X` for a finite extension `K(X) ⊆ K(Y)`. For `x ∈ K(X)^×` and `ι : K(Y) → k`,
the pushforward `π_* : J_Y → J_X` sends the normalized Abel point of `(ι, x)` on `Y` to
`[K(Y) : K(X)]` times the normalized Abel point of `(ι|_{K(X)}, x)` on `X`.

Proof. Take the inclusion `L_X → L_Y` of the function fields over `k` (`fractionAlgebra`). The
pole divisor of `x` on `Y_k` is the conorm of its pole divisor on `X_k` (TauCeti's
`Divisor.conorm_poles`). The pushforward sends `AJ_z(η_ι)` to `AJ_{π(z)}(π(η_ι))`
(`homPoint_pushforward_abelValue`), `π(η_ι)` is the point `η_X` along `ι|_{K(X)}`, and the centre
of a place of `L_Y` maps to the centre of the place of `L_X` below it
(`tensorCentre_comp_restrict`).
Over the algebraically closed `k` the ramification indices of the places above a place of `L_X`
add up to `[L_Y : L_X]` (`abelSum_conorm_eq_finrank_smul`), which is `[K(Y) : K(X)]`
(`finrank_fractionAlgebra`). -/
theorem homPoint_pushforward_normalizedAbel [IsAlgClosed k] [PerfectField K]
    {X Y : SmoothProjCurve K} (𝒥X : X.AbelJacobiSystem) (𝒥Y : Y.AbelJacobiSystem)
    (π : Y.toOver ⟶ X.toOver) {EX EY : Type} [Field EX] [Algebra K EX] [Field EY] [Algebra K EY]
    [Algebra EX EY] [IsScalarTower K EX EY] [FiniteDimensional EX EY]
    (ηX : spec K EX ⟶ X.toOver) (hflatX : Flat ηX.left) (hmonoX : Mono ηX.left)
    (ηY : spec K EY ⟶ Y.toOver) (hflatY : Flat ηY.left) (hmonoY : Mono ηY.left)
    (hπ : ηY ≫ π = specMap (IsScalarTower.toAlgHom K EX EY) ≫ ηX)
    {LX LY : Type} [Field LX] [Algebra k LX] [Algebra (k ⊗[K] EX) LX]
    [IsScalarTower k (k ⊗[K] EX) LX] [IsFractionRing (k ⊗[K] EX) LX]
    [Field LY] [Algebra k LY] [Algebra (k ⊗[K] EY) LY]
    [IsScalarTower k (k ⊗[K] EY) LY] [IsFractionRing (k ⊗[K] EY) LY]
    (hLX : TauCeti.IsFunctionField k LX) (hLY : TauCeti.IsFunctionField k LY)
    (ι : EY →ₐ[K] k) (x : EXˣ) :
    AV.homPoint (A := ofTC 𝒥Y.J) (A' := ofTC 𝒥X.J)
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom (𝒥Y.pushforward 𝒥X π)) k
        (normalizedAbel 𝒥Y ηY hLY ι (Units.map (algebraMap EX EY : EX →* EY) x)) =
      Module.finrank EX EY •
        normalizedAbel 𝒥X ηX hLX (ι.comp (IsScalarTower.toAlgHom K EX EY)) x := by
  let _ := fractionAlgebra K k EX EY LX LY
  have _ := fractionAlgebra_isScalarTower (K := K) (k := k) (EX := EX) (EY := EY) (LX := LX)
    (LY := LY)
  have hrank := finrank_fractionAlgebra (K := K) (k := k) (EX := EX) (EY := EY) (LX := LX)
    (LY := LY)
  have _ : FiniteDimensional LX LY :=
    Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)
  have hc := fractionAlgebra_algebraMap (K := K) (k := k) (EX := EX) (EY := EY) (LX := LX)
    (LY := LY)
  have hx : Units.map (algebraMap LX LY : LX →* LY) (Units.map (inc (K := K) k LX).toMonoidHom x) =
      Units.map (inc (K := K) k LY).toMonoidHom (Units.map (algebraMap EX EY : EX →* EY) x) :=
    Units.ext (hc ((1 : k) ⊗ₜ[K] (x : EX)))
  have hα (R : TauCeti.Place k LY) :
      AV.homPoint (A := ofTC 𝒥Y.J) (A' := ofTC 𝒥X.J)
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom (𝒥Y.pushforward 𝒥X π)) k
        (placeAbel 𝒥Y ηY hLY ι R) =
      placeAbel 𝒥X ηX hLX (ι.comp (IsScalarTower.toAlgHom K EX EY)) (R.restrict k LX) := by
    unfold placeAbel
    rw [homPoint_pushforward_abelValue, tensorCentre_comp_restrict π ηX ηY hπ hLX hLY hc R,
      Category.assoc, hπ, ← Category.assoc, ← specMap_comp]
  unfold normalizedAbel
  rw [← hx, ← TauCeti.Divisor.conorm_poles k LY hLX hLY, map_abelSum]
  simp_rw [hα]
  rw [abelSum_conorm_eq_finrank_smul hLX hLY, hrank]

end Pushforward

end SectionConjecture
