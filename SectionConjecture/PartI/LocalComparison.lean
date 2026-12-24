import SectionConjecture.PartI.MarkedExtension

/-!
# Change of completions for a marked residue graph

Draft §8, Lemma 8.2 (`lem:graph`), first paragraph ("Take a finite Galois field `L/ℚ`
containing all embeddings"). For base change of the marks to that field, a marked residue
graph at a place `v` of `K` uses an integral comparison `β₀` of the local algebraic
closure of `K_v`. At a place `w` of `L` where the embedding of the geometric constants is
compatible with an integral comparison `β`, the restriction of `β₀` to `K_v` factors
through `β`, along the conjugate copy of `K` in `L`. This gives a unique continuous copy
of `K_v` in `L_w` with the same integers. Integral comparisons are onto, so the two local
algebraic closures are identified compatibly with `β₀` and `β`.
-/

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers mem_integers)
open scoped _root_.NumberField

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

section Normed

/-- A ring map of normed fields that sends the closed unit ball into the closed unit ball
detects it, once an element of positive norm maps into the open unit ball. -/
theorem norm_le_one_iff_of_maps_unitBall {A B : Type*} [NormedField A] [NormedField B]
    (j : A →+* B) (c : A) (hc : 0 < ‖c‖) (hjc : ‖j c‖ < 1)
    (h : ∀ a : A, ‖a‖ ≤ 1 → ‖j a‖ ≤ 1) (a : A) : ‖j a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  refine ⟨fun ha ↦ le_of_not_gt fun hlt ↦ ?_, h a⟩
  have hlt' : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc hlt'
  have hbound : ‖a⁻¹ ^ n / c‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact (div_le_one hc).mpr hn.le
  have ht := h _ hbound
  rw [map_div₀, norm_div, map_pow, norm_pow, map_inv₀, norm_inv] at ht
  have hja : 0 < ‖j a‖ := norm_pos_iff.mpr ((map_ne_zero j).mpr (norm_pos_iff.mp
    (zero_lt_one.trans hlt)))
  have hjc' : 0 < ‖j c‖ := norm_pos_iff.mpr ((map_ne_zero j).mpr (norm_pos_iff.mp hc))
  exact hjc.not_ge ((one_le_pow₀ (one_le_inv₀ hja |>.mpr ha)).trans
    ((div_le_one hjc').mp ht))

/-- Under the same hypotheses the ring map is continuous: `‖a‖ < ‖c‖ ^ n` forces
`‖j a‖ ≤ ‖j c‖ ^ n`. -/
theorem continuous_of_maps_unitBall {A B : Type*} [NormedField A] [NormedField B]
    (j : A →+* B) (c : A) (hc : 0 < ‖c‖) (hjc : ‖j c‖ < 1)
    (h : ∀ a : A, ‖a‖ ≤ 1 → ‖j a‖ ≤ 1) : Continuous j := by
  refine continuous_of_continuousAt_zero j ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hjc
  have hcn : 0 < ‖c‖ ^ n := pow_pos hc n
  refine ⟨‖c‖ ^ n, hcn, ?_⟩
  intro a ha
  rw [dist_zero_right] at ha
  rw [map_zero, dist_zero_right]
  have hb : ‖a / c ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact (div_le_one hcn).mpr ha.le
  have hja := h _ hb
  rw [map_div₀, norm_div, map_pow, norm_pow] at hja
  have hjc0 : 0 < ‖j c‖ ^ n :=
    pow_pos (norm_pos_iff.mpr ((map_ne_zero j).mpr (norm_pos_iff.mp hc))) n
  exact ((div_le_one hjc0).mp hja).trans_lt hn

end Normed

section Integral

variable {K : Type} [Field K] [NumberField K]

/-- An integral local comparison detects the integers of the completion. -/
theorem norm_le_one_iff_of_isIntegralLocalEmbedding {p : ℕ} [Fact p.Prime]
    {w : HeightOneSpectrum (𝓞 K)}
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) (a : (SAV.Place.finite w).Completion) :
    ‖β (algebraMap (SAV.Place.finite w).Completion _ a)‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  let j := β.comp (algebraMap (SAV.Place.finite w).Completion
    (AlgebraicClosure (SAV.Place.finite w).Completion))
  have hc : 0 < ‖(p : (SAV.Place.finite w).Completion)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hle (a : w.adicCompletion K) (ha : ‖a‖ ≤ 1) : ‖j a‖ ≤ 1 :=
    mem_integers.mp (hβ a (Valued.toNormedField.norm_le_one_iff.mp ha))
  exact norm_le_one_iff_of_maps_unitBall j _ hc
    (by rw [map_natCast]; exact norm_natCast_lt_one_qpbar p) hle a

/-- The restriction of an integral local comparison to the completion is continuous. -/
theorem continuous_of_isIntegralLocalEmbedding {p : ℕ} [Fact p.Prime]
    {w : HeightOneSpectrum (𝓞 K)}
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) :
    Continuous (β.comp (algebraMap (SAV.Place.finite w).Completion
      (AlgebraicClosure (SAV.Place.finite w).Completion))) := by
  let j := β.comp (algebraMap (SAV.Place.finite w).Completion
    (AlgebraicClosure (SAV.Place.finite w).Completion))
  have hc : 0 < ‖(p : (SAV.Place.finite w).Completion)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hle (a : w.adicCompletion K) (ha : ‖a‖ ≤ 1) : ‖j a‖ ≤ 1 :=
    mem_integers.mp (hβ a (Valued.toNormedField.norm_le_one_iff.mp ha))
  exact continuous_of_maps_unitBall j _ hc
    (by rw [map_natCast]; exact norm_natCast_lt_one_qpbar p) hle

/-- Continuous ring maps from `ℚ_p` agree with the structure map, by density of `ℚ`. -/
theorem comp_eq_algebraMap_of_continuous {p : ℕ} [Fact p.Prime] {E : Type*} [Ring E]
    [TopologicalSpace E] (ι : ℚ_[p] →+* E) (hι : Continuous ι) (j : E →+* Qpbar p)
    (hj : Continuous j) : j.comp ι = algebraMap ℚ_[p] (Qpbar p) := by
  have h : (⇑j ∘ ⇑ι) = ⇑(algebraMap ℚ_[p] (Qpbar p)) :=
    (Padic.denseRange_ratCast p).equalizer (hj.comp hι) (continuous_algebraMap ℚ_[p] (Qpbar p))
      (funext fun q ↦ (map_ratCast (j.comp ι) q).trans
        (map_ratCast (algebraMap ℚ_[p] (Qpbar p)) q).symm)
  exact RingHom.ext fun x ↦ congrFun h x

/-- A continuous embedding of a completion above `p` has closed image: it is a
finite-dimensional `ℚ_p`-subspace. -/
theorem isClosed_range_of_continuous {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 K))
    (hw : ‖(p : (SAV.Place.finite w).Completion)‖ < 1)
    (j : (SAV.Place.finite w).Completion →+* Qpbar p) (hj : Continuous j) :
    IsClosed (Set.range j) := by
  let V := (SAV.Place.finite w).Completion
  obtain ⟨ι, hι, hfin⟩ := exists_padic_of_norm_lt_one p w hw
  let : Algebra ℚ_[p] V := ι.toAlgebra
  have : FiniteDimensional ℚ_[p] V := hfin
  have hcomm := comp_eq_algebraMap_of_continuous ι hι j hj
  let J : V →ₐ[ℚ_[p]] Qpbar p := ⟨j, fun q ↦ RingHom.congr_fun hcomm q⟩
  have hset : Set.range j = (LinearMap.range J.toLinearMap : Set (Qpbar p)) := by
    ext x
    rw [SetLike.mem_coe, LinearMap.mem_range, Set.mem_range]
    exact Iff.rfl
  rw [hset]
  exact Submodule.closed_of_finiteDimensional _

/-- Every integral local comparison is onto: it is a `ℚ_p`-embedding of one algebraic
closure of `ℚ_p` into another. -/
theorem surjective_of_isIntegralLocalEmbedding {p : ℕ} [Fact p.Prime]
    {w : HeightOneSpectrum (𝓞 K)}
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) : Function.Surjective β := by
  let V := (SAV.Place.finite w).Completion
  let Av := AlgebraicClosure V
  obtain ⟨ι, hι, hfin⟩ :=
    exists_padic_of_norm_lt_one p w (norm_natCast_lt_one_of_isIntegralLocalEmbedding hβ)
  let : Algebra ℚ_[p] V := ι.toAlgebra
  have : FiniteDimensional ℚ_[p] V := hfin
  have : IsAlgClosure ℚ_[p] Av := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] V Av⟩
  have hcomm := comp_eq_algebraMap_of_continuous ι hι (β.comp (algebraMap V Av))
    (continuous_of_isIntegralLocalEmbedding hβ)
  let b : Av →ₐ[ℚ_[p]] Qpbar p := ⟨β, fun q ↦ by
    change β (algebraMap ℚ_[p] Av q) = algebraMap ℚ_[p] (Qpbar p) q
    rw [IsScalarTower.algebraMap_apply ℚ_[p] V Av]
    exact RingHom.congr_fun hcomm q⟩
  let E : Qpbar p ≃ₐ[ℚ_[p]] Av := IsAlgClosure.equiv ℚ_[p] (Qpbar p) Av
  have : Algebra.IsAlgebraic ℚ_[p] (Qpbar p) := IsAlgClosure.isAlgebraic
  intro y
  obtain ⟨x, hx⟩ := (Algebra.IsAlgebraic.algHom_bijective (b.comp E.toAlgHom)).2 y
  exact ⟨E x, hx⟩

/-- **Factorization through the new completion** (draft §8, `lem:graph`). A continuous
embedding of `K_v` whose values on `K` lie in the closed image of `L_w` factors through
`L_w`, extending the given map of number fields. -/
theorem exists_completion_map_of_base {L : Type} [Field L] [NumberField L]
    {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (B : (SAV.Place.finite v).Completion →+* Qpbar p) (hB : Continuous B)
    (A : (SAV.Place.finite w).Completion →+* Qpbar p) (hA : IsClosed (Set.range A))
    (κ : K →+* L) (hκ : ∀ a : K, B (algebraMap K _ a) = A (algebraMap L _ (κ a))) :
    ∃ ι : (SAV.Place.finite v).Completion →+* (SAV.Place.finite w).Completion,
      (∀ x, A (ι x) = B x) ∧ ∀ a : K, ι (algebraMap K _ a) = algebraMap L _ (κ a) := by
  have hsub : Set.range (algebraMap K (SAV.Place.finite v).Completion) ⊆
      B ⁻¹' Set.range A := by
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap L _ (κ a), (hκ a).symm⟩
  have hmap (x : (SAV.Place.finite v).Completion) : B x ∈ Set.range A :=
    closure_minimal hsub (hA.preimage hB) (SAV.Place.denseRange_completionMap (.finite v) x)
  obtain ⟨χ, hχ⟩ := B.toRatAlgHom.factor_range A.toRatAlgHom hmap
  refine ⟨χ.toRingHom, fun x ↦ hχ x, fun a ↦ A.injective ?_⟩
  exact (hχ (algebraMap K _ a)).trans (hκ a)

/-- Two integral local comparisons are identified through an isomorphism of the local
algebraic closures. -/
theorem exists_closureEquiv_of_isIntegralLocalEmbedding {L : Type} [Field L] [NumberField L]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    {β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p}
    (hβ₀ : IsIntegralLocalEmbedding v β₀)
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding w β) :
    ∃ ι' : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
        AlgebraicClosure (SAV.Place.finite w).Completion, ∀ x, β (ι' x) = β₀ x := by
  let b₀ := RingEquiv.ofBijective β₀ ⟨β₀.injective, surjective_of_isIntegralLocalEmbedding hβ₀⟩
  let b := RingEquiv.ofBijective β ⟨β.injective, surjective_of_isIntegralLocalEmbedding hβ⟩
  exact ⟨b₀.trans b.symm, fun x ↦ b.apply_symm_apply (β₀ x)⟩

/-- The identification of local closures extends the copy of the completion. -/
theorem closureEquiv_algebraMap {L : Type} [Field L] [NumberField L]
    {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    {β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p}
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p}
    (ι' : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion) (hι' : ∀ x, β (ι' x) = β₀ x)
    (ι : (SAV.Place.finite v).Completion →+* (SAV.Place.finite w).Completion)
    (hι : ∀ x, β (algebraMap _ _ (ι x)) = β₀ (algebraMap _ _ x))
    (x : (SAV.Place.finite v).Completion) :
    ι' (algebraMap _ _ x) = algebraMap _ _ (ι x) :=
  β.injective ((hι' (algebraMap _ _ x)).trans (hι x).symm)

end Integral

section Change

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}

/-- An embedding of the constants inside a residue graph is the composite of Galois
restriction, the constants of the mark, its residue map and the comparison. -/
theorem apply_eq_of_twistedMarkedGraph {w₀ : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w₀)) (g : Gal(Ω F / F)) {p : ℕ} [Fact p.Prime]
    (β₀ : AlgebraicClosure (SAV.Place.finite w₀).Completion →+* Qpbar p)
    {t : Kbar K F → Qpbar p}
    (ht : ∀ a : Kbar K F, ((a : Ω F), t a) ∈ twistedMarkedGraph Z g β₀) (a : Kbar K F) :
    t a = β₀ (Z.r (Z.c (res K F g a))) := by
  have hmem := ht a
  change (a : Ω F) ∈ geomField K F ∧
    ∃ h : g (a : Ω F) ∈ Z.W, β₀ (Z.r ⟨g (a : Ω F), h⟩) = t a at hmem
  obtain ⟨-, hz, hval⟩ := hmem
  have heq : (⟨g (a : Ω F), hz⟩ : Z.W) = Z.c (res K F g a) :=
    Subtype.ext ((res_apply_coe K F g a).symm.trans (Z.coe_c _).symm)
  rw [← hval, heq]

/-- On the original constants a residue graph is the comparison on the completion. -/
theorem apply_algebraMap_of_twistedMarkedGraph {w₀ : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w₀)) (g : Gal(Ω F / F)) {p : ℕ} [Fact p.Prime]
    (β₀ : AlgebraicClosure (SAV.Place.finite w₀).Completion →+* Qpbar p)
    {t : Kbar K F → Qpbar p}
    (ht : ∀ a : Kbar K F, ((a : Ω F), t a) ∈ twistedMarkedGraph Z g β₀) (c : K) :
    t (algebraMap K (Kbar K F) c) = β₀ (algebraMap (SAV.Place.finite w₀).Completion _
      (algebraMap K (SAV.Place.finite w₀).Completion c)) := by
  rw [apply_eq_of_twistedMarkedGraph Z g β₀ ht, AlgEquiv.commutes, AlgHom.commutes,
    AlgHom.commutes, IsScalarTower.algebraMap_apply K (SAV.Place.finite w₀).Completion
      (AlgebraicClosure (SAV.Place.finite w₀).Completion) c]

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

/-- Identify the two local algebraic closures using the aligned residue graph
of draft §8, `lem:graph`. Local Galois elements on the extended side restrict
to local Galois elements over the original completion. -/
theorem exists_equiv_of_aligned_graph {L : Type} [Field L] [NumberField L]
    {j : L →+* Kbar K F} (κ : K →+* L)
    (hκ : ∀ a : K, j (κ a) = algebraMap K (Kbar K F) a) (B : MarkedConstantExtension j)
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType} {fL : GK L B.fieldType → Pi1 L B.fieldType}
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (T : MarkedPlace φL fL (SAV.Place.finite w))
    (g : Gal(Ω F / F)) {p : Nat.Primes} {e : Kbar K F →+* Qpbar p}
    (he : CompatibleLocalEmbedding j p w e)
    {β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p}
    (hβ₀ : IsIntegralLocalEmbedding v β₀)
    (hG : ∀ a : Kbar K F, ((a : Ω F), e a) ∈ twistedMarkedGraph Z g β₀) :
    ∃ D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
        AlgebraicClosure (SAV.Place.finite w).Completion,
      (∀ t : L, D (Z.r (Z.c (res K F g (j t)))) = T.r (T.c (B.w (j t)))) ∧
        ∀ s : SAV.GK (SAV.Place.finite w).Completion,
          ∃ s' : SAV.GK (SAV.Place.finite v).Completion, ∀ x, D (s' x) = s (D x) := by
  obtain ⟨β, hβ, hβe⟩ := he
  let Kv := (SAV.Place.finite v).Completion
  let Lw := (SAV.Place.finite w).Completion
  let A := β.comp (algebraMap Lw (AlgebraicClosure Lw))
  let C := β₀.comp (algebraMap Kv (AlgebraicClosure Kv))
  have hw : ‖(p.val : Lw)‖ < 1 := norm_natCast_lt_one_of_isIntegralLocalEmbedding hβ
  have hbase (a : K) : C (algebraMap K Kv a) = A (algebraMap L Lw (κ a)) := by
    have h1 := apply_algebraMap_of_twistedMarkedGraph Z g β₀ (t := e) hG a
    change e (algebraMap K (Kbar K F) a) = C (algebraMap K Kv a) at h1
    rw [← h1, ← hκ a]
    exact hβe (κ a)
  obtain ⟨ι, hιA, _⟩ := exists_completion_map_of_base v w C
    (continuous_of_isIntegralLocalEmbedding hβ₀) A
    (isClosed_range_of_continuous w hw A (continuous_of_isIntegralLocalEmbedding hβ)) κ hbase
  obtain ⟨D, hD⟩ := exists_closureEquiv_of_isIntegralLocalEmbedding hβ₀ hβ
  refine ⟨D, fun t ↦ β.injective ?_, fun s ↦ ?_⟩
  · rw [hD, ← apply_eq_of_twistedMarkedGraph Z g β₀ (t := e) hG (j t), hβe,
      B.w_base, AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply L Lw (AlgebraicClosure Lw)]
  · let t := D.trans (s.toRingEquiv.trans D.symm)
    have ht (x : Kv) : t (algebraMap Kv _ x) = algebraMap Kv _ x := by
      change D.symm (s (D (algebraMap Kv _ x))) = _
      apply D.injective
      rw [D.apply_symm_apply, closureEquiv_algebraMap D hD ι hιA, s.commutes]
    exact ⟨AlgEquiv.ofRingEquiv (f := t) ht, fun x ↦ D.apply_symm_apply (s (D x))⟩

end Change

end SectionConjecture.PartI
