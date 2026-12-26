import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.DualityTrivialZMod
import SectionConjecture.Standard.PadicSylow
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# The Hilbert symbol of a field with the absolute Galois group of a local field

Let `F` be a nonarchimedean local field and `K` a field, both containing a primitive `p`-th root of
unity, with isomorphic absolute Galois groups. The cup product
`H¹(G_K, ℤ/p) × H¹(G_K, ℤ/p) → H²(G_K, ℤ/p)` depends only on `G_K`, so it is a perfect pairing with
`H²(G_K, ℤ/p) ≅ ℤ/p`, because that is so for `F`. By Kummer theory for `K` it is a pairing
`Kˣ × Kˣ → ℤ/p` whose right kernel is `Kˣᵖ`, and it satisfies the Steinberg relation
`(a, 1 - a) = 0`, since `a` is a norm from `K(ᵖ√(1 - a))` (`exists_symbol_of_equiv`).

The references are J.-P. Serre, *Local Fields*, GTM 67, Chapter XIV, §2, and J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274, for the symbols.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

open Polynomial in
/-- The Steinberg relation for the cup product of Kummer classes: `(a) ∪ (b) = 0` if `a + b = 1`.
If `b` is not a `p`-th power, then `a = 1 - b` is the norm of `1 - s` from `K(s)`, `s ^ p = b`. -/
theorem cup_kummerClass_eq_zero {K : Type} [Field K] {p : ℕ} [NeZero p] (hp : p.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (hn : IsUnit (p : K)) {a b : Kˣ} (hab : (a : K) + b = 1) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass K hn a) (kummerClass K hn b) = 0 := by
  by_cases hb : b ∈ powerSubgroup Kˣ p
  · rw [(kummerClass_eq_zero_iff K hn).2 hb, map_zero]
  have hirr : Irreducible (X ^ p - C (b : K)) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun c hc ↦ hb ?_
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact b.ne_zero (by rw [← hc, zero_pow hp.ne_zero])
    exact (mem_powerSubgroup_iff _).2 ⟨Units.mk0 c hc0, Units.ext hc⟩
  have hmonic : (X ^ p - C (b : K)).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have := Fact.mk hirr
  have : FiniteDimensional K (AdjoinRoot (X ^ p - C (b : K))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hroot : AdjoinRoot.root (X ^ p - C (b : K)) ^ p =
      algebraMap K (AdjoinRoot (X ^ p - C (b : K))) b := by
    have h := AdjoinRoot.eval₂_root (X ^ p - C (b : K))
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    exact sub_eq_zero.1 h
  refine (cup_kummerClass_eq_zero_iff_mem_normGroup hζ hn a b hroot
    (IntermediateField.adjoin_root_eq_top _)).2 (mem_normGroup_iff.2 ?_)
  have hnorm : Algebra.norm K
      (AdjoinRoot.of (X ^ p - C (b : K)) 1 - AdjoinRoot.root (X ^ p - C (b : K))) = a := by
    rw [AdjoinRoot.norm_algebraMap_sub_root hmonic]
    simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow]
    exact sub_eq_of_eq_add hab.symm
  refine ⟨Units.mk0 (AdjoinRoot.of (X ^ p - C (b : K)) 1 - AdjoinRoot.root _) fun h0 ↦ ?_, hnorm⟩
  rw [h0, Algebra.norm_zero] at hnorm
  exact a.ne_zero hnorm.symm

/-- **The Hilbert symbol of `K` from the Galois group.** Let `F` be a nonarchimedean local field
and `K` a field, both containing a primitive `p`-th root of unity, with isomorphic absolute Galois
groups. Then there is a bilinear pairing `Kˣ × Kˣ → ℤ/p` that satisfies the Steinberg relation and
whose right kernel is `Kˣᵖ`. -/
theorem exists_symbol_of_equiv {K F : Type} [Field K] [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ} [NeZero p] (hp : p.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {ξ : F} (hξ : IsPrimitiveRoot ξ p)
    (e : Field.absoluteGaloisGroup F ≃ₜ* Field.absoluteGaloisGroup K) :
    ∃ s : Kˣ →* Kˣ →* Multiplicative (ZMod p), (∀ a b : Kˣ, (a : K) + b = 1 → s a b = 1) ∧
      ∀ b : Kˣ, (∀ a, s a b = 1) → b ∈ (powMonoidHom p : Kˣ →* Kˣ).range := by
  have hn : IsUnit (p : K) := hζ.neZero'.out.isUnit
  let G := Field.absoluteGaloisGroup K
  let κ : Additive Kˣ →+ cohomFp p G 1 := AddMonoidHom.mk'
    (fun a ↦ muNRepCohomologyEquivTrivialFp p K hζ 1 (kummerClass K hn a.toMul)) fun a b ↦ by
      rw [toMul_add, kummerClass_mul, map_add]
  let tr : cohomFp p G 2 ≃+ ZMod p :=
    (cohomFpLinearEquiv p e 2).symm.toAddEquiv.trans (h2FpEquivZMod hξ)
  let s₀ : Additive Kˣ →+ Additive Kˣ →+ ZMod p := AddMonoidHom.mk'
    (fun a ↦ (tr.toAddMonoidHom.comp (cupFp p G (κ a)).toAddMonoidHom).comp κ) fun a b ↦ by
      ext x
      simp
  have hs₀ (a b : Kˣ) : s₀ (.ofMul a) (.ofMul b) = tr (cupFp p G (κ (.ofMul a)) (κ (.ofMul b))) :=
    rfl
  let s : Kˣ →* Kˣ →* Multiplicative (ZMod p) := MonoidHom.mk'
    (fun a ↦ AddMonoidHom.toMultiplicativeRight (s₀ (.ofMul a))) fun a b ↦ by
      ext x
      simp
  have hs (a b : Kˣ) : s a b = 1 ↔ cupFp p G (κ (.ofMul a)) (κ (.ofMul b)) = 0 := by
    rw [← map_eq_zero_iff tr tr.injective, ← hs₀]
    rfl
  refine ⟨s, fun a b hab ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hs]
    change cupFp p G (muNRepCohomologyEquivTrivialFp p K hζ 1 (kummerClass K hn a))
      (muNRepCohomologyEquivTrivialFp p K hζ 1 (kummerClass K hn b)) = 0
    rw [← muNRepCohomologyEquivTrivialFp_kummerCupPairing_cup,
      cup_kummerClass_eq_zero hp hζ hn hab, map_zero]
  · have hbij : Function.Injective (cupFp p (Field.absoluteGaloisGroup F)) :=
      (cupFp_bijective_of_isPrimitiveRoot hξ).1
    let φ : Field.absoluteGaloisGroup F →ₜ* G := ContinuousMonoidHom.toContinuousMonoidHom e
    have hφ (n : ℕ) (x : cohomFp p G n) :
        (cohomFpLinearEquiv p e n).symm x = cohomFpMap p φ n x := cohomFpLinearEquiv_symm_apply ..
    have h1 : cohomFpMap p φ 1 (κ (.ofMul b)) = 0 := by
      refine (injective_iff_map_eq_zero _).1 hbij _ (LinearMap.ext fun y ↦ ?_)
      rw [LinearMap.zero_apply, cupFp_eq_zero_comm]
      obtain ⟨y, rfl⟩ := (cohomFpLinearEquiv p e 1).symm.surjective y
      obtain ⟨y, rfl⟩ := (muNRepCohomologyEquivTrivialFp p K hζ 1).surjective y
      obtain ⟨a, rfl⟩ := kummerClass_surjective K hn y
      have h := (hs a b).1 (hb a)
      rw [hφ]
      change cupFp p _ (cohomFpMap p φ 1 (κ (.ofMul a))) _ = 0
      rw [← cupFp_map, h, map_zero]
    rw [← hφ, LinearEquiv.map_eq_zero_iff] at h1
    have h2 : kummerClass K hn b = 0 := (LinearEquiv.map_eq_zero_iff _).1 h1
    rw [← powerSubgroup_eq_range_powMonoidHom]
    exact (kummerClass_eq_zero_iff K hn).1 h2

open IntermediateField in
/-- Restriction of scalars `Gal(L/E) → Gal(L/k)` is continuous. -/
private theorem continuous_forget {k L : Type} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] (E : IntermediateField k L) :
    Continuous (AlgEquiv.restrictScalarsHom k : Gal(L/E) →* Gal(L/k)) := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun U hU ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨M, hM, hMU⟩ := hU
  have hfg : Algebra.EssFiniteType k M := inferInstance
  rw [essFiniteType_iff, fg_def] at hfg
  obtain ⟨s, hs, rfl⟩ := hfg
  rw [krullTopology_mem_nhds_one_iff]
  have := hs.to_subtype
  refine ⟨adjoin E s, finiteDimensional_adjoin (fun x _ ↦
    (Algebra.IsIntegral.isIntegral (R := k) x).tower_top), fun σ hσ ↦ hMU ?_⟩
  let τ := σ.restrictScalars k
  have hfix : (adjoin k s).toSubfield ≤ τ.toRingHom.eqLocusField (RingHom.id _) := by
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · exact τ.commutes a
    · exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ x (subset_adjoin E s hx)
  exact (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun _ hx ↦ hfix hx

/-- The subgroup of `Gal(Ω/k)` fixing `L`, with its subspace topology, is the absolute Galois group
of `L`. -/
theorem nonempty_fixingSubgroup_equiv {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] (L : IntermediateField k Ω) :
    Nonempty (L.fixingSubgroup ≃ₜ* Field.absoluteGaloisGroup L) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : Algebra.IsAlgebraic L Ω := .tower_top (K := k) L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : T2Space Gal(Ω/k) := krullTopology_t2
  have : IsGalois L Ω := ⟨⟩
  let e₀ : Gal(Ω/L) ≃ₜ* L.fixingSubgroup :=
    { L.fixingSubgroupEquiv.symm with
      continuous_toFun := (continuous_forget L).subtype_mk _
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := L.fixingSubgroupEquiv.symm.toEquiv)
        ((continuous_forget L).subtype_mk _) }
  let φ : Ω ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  let e₁ : Gal(Ω/L) ≃ₜ* Field.absoluteGaloisGroup L :=
    { toMulEquiv := AlgEquiv.autCongr φ
      continuous_toFun := continuous_algEquiv_autCongr φ
      continuous_invFun := continuous_algEquiv_autCongr φ.symm }
  exact ⟨e₀.symm.trans e₁⟩

end SectionConjecture.Standard
