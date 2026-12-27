import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.SubgroupInvariant
import SectionConjecture.Standard.LocalDimension
import SectionConjecture.Standard.LocalInvariant
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
import TauCeti.RepresentationTheory.Homological.ContCohomology.Devissage

/-!
# Vanishing of cohomology over an algebraic extension with divisible multiplicative group

Let `K` be a nonarchimedean local field of characteristic zero, `H` a closed subgroup of
`G_K = Gal(Kˢ/K)` with fixed field `F`, and `q` a prime such that `μ_q ⊆ F` and `Fˣ` is
`q`-divisible. Then `Hⁱ(H, M) = 0` for all `i ≥ 1` and every finite trivial `H`-module `M` whose
order is a power of `q`; more generally for every finite trivial `M` such that all primes `q ∣ #M`
have this property (`subsingleton_continuousCohomology_of_divisible`).

* Degree one: `H¹(F, μ_q) = Fˣ / Fˣ^q` by Kummer theory and Hilbert 90.
* Degree two: `H²(F, μ_q) = Br(F)[q]`. Since `H¹(F, ℤ/q^k) = 0`, the field `F` contains the
  unramified extensions of `K` of degree `q^k` for all `k`, so `q^∞` divides `[F : K]`, and
  restriction multiplies the local invariant by the degree.
* Degrees `≥ 3`: the cohomological dimension of `G_K` is two.

J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Theorem 7.1.8 and Corollary 10.11.6 (and their proofs).
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.ContinuousCohomology

section Devissage

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

/-- **Dévissage for trivial modules.** If `Hⁱ(H, A) = 0` for the trivial modules `A` of prime
order dividing `#M`, then `Hⁱ(H, M) = 0` for the finite trivial module `M`. -/
theorem subsingleton_continuousCohomology_of_forall_prime_card (i : ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction H M]
    [ContinuousSMul H M] [Finite M] (htriv : ∀ (h : H) (m : M), h • m = m)
    (hA : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A]
      [DiscreteTopology A] [DistribMulAction H A] [ContinuousSMul H A],
      Nat.card A = q → (∀ (h : H) (a : A), h • a = a) →
      Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H A))) :
    Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H M)) := by
  suffices key : ∀ (k : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction H M] [ContinuousSMul H M] [Finite M], (∀ (h : H) (m : M), h • m = m) →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card M → ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A]
        [DiscreteTopology A] [DistribMulAction H A] [ContinuousSMul H A],
        Nat.card A = q → (∀ (h : H) (a : A), h • a = a) →
        Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H A))) → Nat.card M = k →
      Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H M)) from
    key _ M htriv hA rfl
  clear hA htriv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M _ _ _ _ _ _ htriv hA hk
  rcases subsingleton_or_nontrivial M with hM | hM
  · -- the identity of the zero module is the zero map
    have h0 : 𝟙 (ofDiscreteModule ℤ H M) = 0 :=
      TopRep.hom_ext (DFunLike.ext _ _ fun (_ : M) ↦ Subsingleton.elim (α := M) _ _)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hx := ConcreteCategory.congr_hom
      (ContinuousCohomology.coeffMap_id (ofDiscreteModule ℤ H M) i) x
    rw [h0] at hx
    refine hx.symm.trans ?_
    exact ConcreteCategory.congr_hom
      ((ContinuousCohomology.continuousCohomologyFunctor ℤ H i).map_zero _ _) x
  · have hcard : Nat.card M ≠ 1 := (Finite.one_lt_card_iff_nontrivial.2 hM).ne'
    obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd hcard
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q hqM
    let P := AddSubgroup.zmultiples x
    have hPc : Nat.card P = q := (Nat.card_zmultiples x).trans hx
    have hP : ∀ h : H, ∀ y ∈ P, h • y ∈ P := fun h y hy ↦ (htriv h y).symm ▸ hy
    let := P.restrictDistribMulAction hP
    let := P.quotientDistribMulAction hP
    have : ContinuousSMul H P := P.restrictDistribMulAction_continuousSMul hP
    have : ContinuousAdd M := ⟨continuous_of_discreteTopology⟩
    have : ContinuousSMul H (M ⧸ P) := P.quotientDistribMulAction_continuousSMul hP
    let E := DiscreteShortExact.ofAddSubgroup P hP
    have hdiv : Nat.card (M ⧸ P) ∣ Nat.card M := AddSubgroup.card_quotient_dvd_card P
    have h₁ : Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H P)) :=
      hA q hq hqM P hPc fun h a ↦ Subtype.ext (htriv h a)
    have h₂ : Subsingleton (continuousCohomology i (ofDiscreteModule ℤ H (M ⧸ P))) := by
      refine ih _ ?_ (M ⧸ P) (fun h y ↦ ?_) (fun q hq hqd ↦ hA q hq (hqd.trans hdiv)) rfl
      · rw [← hk, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P, hPc]
        exact lt_mul_of_one_lt_right Nat.card_pos hq.one_lt
      · induction y using QuotientAddGroup.induction_on with
        | H y => exact congrArg (QuotientAddGroup.mk (s := P)) (htriv h y)
    exact subsingleton_of_forall_eq 0 fun y ↦ by
      obtain ⟨z, rfl⟩ := (E.longExact_exact₂ i y).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim z 0]
      exact _root_.map_zero _

omit [CompactSpace H] in
/-- If `H¹(H, M)` vanishes for a trivial discrete module `M`, every continuous homomorphism
`H → M` is trivial. -/
theorem eq_one_of_subsingleton_H1 {M : Type} [CommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction H (Additive M)] [ContinuousSMul H (Additive M)]
    (htriv : ∀ (h : H) (m : Additive M), h • m = m)
    (hM : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ H (Additive M))))
    (φ : H →ₜ* M) (h : H) : φ h = 1 := by
  have : Subsingleton (H1 H (Additive M)) :=
    (explicitH1AddEquivContinuousCohomology H (Additive M)).injective.subsingleton
  have hz : (fun h ↦ Additive.ofMul (φ h) : H → Additive M) ∈ Z1 H (Additive M) :=
    mem_Z1_iff.2 ⟨continuous_ofMul.comp φ.continuous, fun a b ↦ by
      change Additive.ofMul (φ (a * b)) = a • Additive.ofMul (φ b) + Additive.ofMul (φ a)
      rw [htriv, map_mul, ofMul_mul, add_comm]⟩
  obtain ⟨x, hx⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1
    (Subsingleton.elim ((⟨_, hz⟩ : Z1 H (Additive M)) : H1 H (Additive M)) 0))
  have := hx h
  rw [htriv, sub_self] at this
  exact Additive.ofMul.injective this.symm

end Devissage

section Local

variable (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- `q` is **good** for `H ≤ G_K` with fixed field `F` if `μ_q ⊆ F` and `Fˣ` is `q`-divisible. -/
structure IsDivisibleAt (H : Subgroup (AbsoluteGaloisGroup K)) (q : ℕ) : Prop where
  /-- `H` fixes the `q`-th roots of unity. -/
  smul_kummerCoeff : ∀ (h : H) (x : KummerCoeff K q), h • x = x
  /-- Every unit fixed by `H` is the `q`-th power of a unit fixed by `H`. -/
  exists_nsmul_eq : ∀ u : UnitsCoeff K, (∀ h : H, h • u = u) →
    ∃ v : UnitsCoeff K, (∀ h : H, h • v = v) ∧ q • v = u

variable {K} {H : Subgroup (AbsoluteGaloisGroup K)} {q : ℕ}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- `H¹(H, μ_q) = Fˣ / Fˣ^q = 0` if `q` is good for `H`. -/
theorem subsingleton_H1_kummerCoeff_of_divisible (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (hq : q.Prime) (h : IsDivisibleAt K H q) :
    Subsingleton (H1 H (KummerCoeff K q)) := by
  have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
  let R := (kummerShortExact K q hqK).restrict H
  have := subsingleton_H1_unitsCoeff_of_isClosed K H hH
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx : x ∈ R.explicitDelta0.range := by
    rw [R.explicitLongExact_H1A]
    exact AddMonoidHom.mem_ker.2 (Subsingleton.elim _ _)
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv, hvu⟩ := h.exists_nsmul_eq u.1 u.2
  have hu : u ∈ (explicitCoeff0 H (UnitsCoeff K) R.projDistribMulActionHom).range :=
    ⟨⟨v, hv⟩, Subtype.ext ((unitsCoeffPow_eq_nsmul K q v).trans hvu)⟩
  rw [R.explicitLongExact_H0C] at hu
  exact hu

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- If `q` is good for `H`, then `H¹(H, ℤ/q) = 0`. -/
theorem subsingleton_one_of_natCard_eq (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (hq : q.Prime) (h : IsDivisibleAt K H q) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction H A] (hA : Nat.card A = q)
    (htriv : ∀ (h : H) (a : A), h • a = a) :
    Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ H A)) := by
  have : Fact q.Prime := ⟨hq⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
  have := subsingleton_H1_kummerCoeff_of_divisible hH hq h
  rw [subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq A hA htriv,
    ← subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq (KummerCoeff K q)
      (natCard_kummerCoeff hqK) h.smul_kummerCoeff]
  exact (explicitH1AddEquivContinuousCohomology H (KummerCoeff K q)).symm.injective.subsingleton

/-- If `q` is good for `H`, then `H` fixes the unramified extensions of `K` of degree `q ^ k`. -/
theorem le_fixingSubgroup_unramifiedExtension
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) (hq : q.Prime) (h : IsDivisibleAt K H q)
    (k : ℕ) : H ≤ (unramifiedExtension K (SeparableClosure K) (q ^ k)).fixingSubgroup := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hf : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
  let E := unramifiedExtension K (SeparableClosure K) (q ^ k)
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) E
  let := finiteIntermediateFieldTopology K (SeparableClosure K) E
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) E
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) E
  have : IsUnramified K E := isUnramified_unramifiedExtension hf
  let : CommGroup Gal(E/K) := IsCyclic.commGroup
  let : TopologicalSpace Gal(E/K) := ⊥
  have : DiscreteTopology Gal(E/K) := ⟨rfl⟩
  let : DistribMulAction H (Additive Gal(E/K)) :=
    { smul _ m := m
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero _ := rfl
      smul_add _ _ _ := rfl }
  have : ContinuousSMul H (Additive Gal(E/K)) := ⟨continuous_snd⟩
  have hcard : Nat.card (Additive Gal(E/K)) = q ^ k :=
    (IsGalois.card_aut_eq_finrank K E).trans (finrank_unramifiedExtension hf)
  have hsub := subsingleton_continuousCohomology_of_forall_prime_card (H := H) 1
    (Additive Gal(E/K)) (fun _ _ ↦ rfl) fun q' hq' hd A _ _ _ _ _ hA htriv ↦ by
      rw [hcard] at hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq' hq).1 (hq'.dvd_of_dvd_pow hd)
      exact subsingleton_one_of_natCard_eq hH hq h A hA htriv
  let r : AbsoluteGaloisGroup K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hker : r.ker = E.fixingSubgroup := IntermediateField.restrictNormalHom_ker E
  have hr : Continuous r := by
    refine continuous_of_continuousAt_one r ?_
    rw [ContinuousAt, map_one, nhds_discrete Gal(E/K), Filter.tendsto_pure]
    have hopen : IsOpen (r.ker : Set (AbsoluteGaloisGroup K)) := by
      rw [hker]
      exact IntermediateField.fixingSubgroup_isOpen E
    exact hopen.mem_nhds r.ker.one_mem
  intro g hg
  rw [← hker]
  exact eq_one_of_subsingleton_H1 (fun _ _ ↦ rfl) hsub
    (⟨r.comp H.subtype, hr.comp continuous_subtype_val⟩ : H →ₜ* Gal(E/K)) ⟨g, hg⟩

private theorem exists_not_pow_dvd {q m : ℕ} (hq : q.Prime) (hm : m ≠ 0) : ∃ k, ¬ q ^ k ∣ m :=
  ⟨m, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (Nat.lt_pow_self hq.one_lt)⟩

/-- If `q` is good for `H`, every open subgroup `V ⊇ H` of `G_K` has an open subgroup `W ⊇ H`
with `q ∣ [V : W]`. -/
theorem exists_open_dvd_relIndex (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) (hq : q.Prime)
    (h : IsDivisibleAt K H q) (V : OpenSubgroup (AbsoluteGaloisGroup K)) (hV : H ≤ V) :
    ∃ W : OpenSubgroup (AbsoluteGaloisGroup K), H ≤ W ∧ W ≤ V ∧
      q ∣ (W : Subgroup (AbsoluteGaloisGroup K)).relIndex V := by
  have hVf : (V : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hVi := hVf.index_ne_zero
  obtain ⟨k, hk⟩ : ∃ k, ¬ q ^ k ∣ (V : Subgroup (AbsoluteGaloisGroup K)).index :=
    exists_not_pow_dvd hq hVi
  let E := unramifiedExtension K (SeparableClosure K) (q ^ k)
  let U : OpenSubgroup (AbsoluteGaloisGroup K) :=
    ⟨E.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E⟩
  have hU : (U : Subgroup (AbsoluteGaloisGroup K)).index = q ^ k :=
    (IntermediateField.finrank_eq_fixingSubgroup_index (SeparableClosure K) E).symm.trans
      (finrank_unramifiedExtension (pow_ne_zero _ hq.ne_zero))
  refine ⟨V ⊓ U, le_inf hV (le_fixingSubgroup_unramifiedExtension hH hq h k), inf_le_left, ?_⟩
  by_contra hnd
  have hmul := Subgroup.relIndex_mul_index
    (show ((V ⊓ U : OpenSubgroup _) : Subgroup (AbsoluteGaloisGroup K)) ≤ V from inf_le_left)
  have hdvd : q ^ k ∣ ((V ⊓ U : OpenSubgroup _) : Subgroup (AbsoluteGaloisGroup K)).index :=
    hU ▸ Subgroup.index_dvd_of_le inf_le_right
  rw [← hmul] at hdvd
  exact hk ((Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hnd)).dvd_of_dvd_mul_left
    hdvd)

private theorem locallyCompactSpace_openSubgroup {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] (V : OpenSubgroup G) : LocallyCompactSpace (V : Subgroup G) :=
  V.isOpen.locallyCompactSpace

omit [CharZero K] in
/-- If `V ⊇ W` are open subgroups of `G_K` and `q ∣ [V : W]`, the restriction
`H²(V, (Kˢ)ˣ) → H²(W, (Kˢ)ˣ)` kills the `q`-torsion: it multiplies the invariant by `[V : W]`. -/
theorem resLE_unitsCoeff_eq_zero (V W : OpenSubgroup (AbsoluteGaloisGroup K))
    (hWV : (W : Subgroup (AbsoluteGaloisGroup K)) ≤ V)
    (hd : q ∣ (W : Subgroup (AbsoluteGaloisGroup K)).relIndex V)
    (b : continuousCohomology 2 (ofDiscreteModule ℤ (V : Subgroup (AbsoluteGaloisGroup K))
      (UnitsCoeff K))) (hb : q • b = 0) :
    (resLE hWV (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)) 2).hom b = 0 := by
  have : CompactSpace (V : Subgroup (AbsoluteGaloisGroup K)) :=
    isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have : CompactSpace (W : Subgroup (AbsoluteGaloisGroup K)) :=
    isCompact_iff_compactSpace.1 W.isClosed.isCompact
  have : (V : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have : (W : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have : LocallyCompactSpace (V : Subgroup (AbsoluteGaloisGroup K)) :=
    @locallyCompactSpace_openSubgroup _ _ _ _ krullTopology_t2 _
  have : LocallyCompactSpace (W : Subgroup (AbsoluteGaloisGroup K)) :=
    @locallyCompactSpace_openSubgroup _ _ _ _ krullTopology_t2 _
  obtain ⟨b, rfl⟩ := (explicitH2AddEquivContinuousCohomology
    (V : Subgroup (AbsoluteGaloisGroup K)) (UnitsCoeff K)).surjective b
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at hb
  have h₀ := explicitH2AddEquivContinuousCohomology_map
    (V : Subgroup (AbsoluteGaloisGroup K)) (UnitsCoeff K)
    (W : Subgroup (AbsoluteGaloisGroup K)) (UnitsCoeff K)
    (ContinuousMonoidHom.subgroupInclusion hWV) (AddMonoidHom.id _) (fun _ _ ↦ rfl) b
  have h₁ : explicitMap2 (V : Subgroup (AbsoluteGaloisGroup K)) (UnitsCoeff K)
      (W : Subgroup (AbsoluteGaloisGroup K)) (UnitsCoeff K)
      (ContinuousMonoidHom.subgroupInclusion hWV) (AddMonoidHom.id _)
      continuous_of_discreteTopology (fun _ _ ↦ rfl) b = 0 := by
    apply (subgroupInvMap K _ W.isOpen).injective
    obtain ⟨c, hc⟩ := hd
    rw [subgroupInvMap_explicitMap2_subgroupInclusion K _ _ V.isOpen W.isOpen hWV b, hc,
      mul_comm, mul_smul, ← map_nsmul, hb, _root_.map_zero, _root_.map_zero, smul_zero]
  rw [h₁, _root_.map_zero] at h₀
  refine Eq.trans ?_ h₀
  rw [resLE_def]
  rfl

/-- `H²(H, μ_q) = Br(F)[q] = 0` if `q` is good for `H`: a class comes from an open `V ⊇ H`, and
its image in the Brauer group dies on any open `W ⊆ V` with `q ∣ [V : W]`. -/
theorem subsingleton_two_kummerCoeff_of_divisible
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) (hq : q.Prime) (h : IsDivisibleAt K H q) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ H (KummerCoeff K q))) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
  let R := (kummerShortExact K q hqK).restrict H
  have := subsingleton_H1_unitsCoeff_of_isClosed K H hH
  have : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ H (UnitsCoeff K))) :=
    (explicitH1AddEquivContinuousCohomology H (UnitsCoeff K)).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun y ↦ R.coeffMap_incl_injective (n := 1) ?_
  rw [_root_.map_zero]
  obtain ⟨V, hHV, x, rfl⟩ := exists_openSubgroup_le_resLE_eq
    (ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (KummerCoeff K q)) hH y
  obtain ⟨W, hHW, hWV, hd⟩ := exists_open_dvd_relIndex hH hq h V hHV
  let X := ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)
  let f : ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K q) ⟶ X :=
    ofDiscreteModuleMap (kummerCoeffIncl K q).toIntLinearMap (kummerCoeffIncl_equivariant K q)
  let b := coeffMap ((TopRep.resFunctor ((V : Subgroup (AbsoluteGaloisGroup K)).subtype :
    V →* AbsoluteGaloisGroup K)).map f) 2 x
  have h₁ : (resLE hHV X 2).hom b = coeffMap ((TopRep.resFunctor (H.subtype :
      H →* AbsoluteGaloisGroup K)).map f) 2 ((resLE hHV _ 2).hom x) :=
    ConcreteCategory.congr_hom (coeffMap_comp_resLE hHV f 2) x
  refine h₁.symm.trans ?_
  have hqx : q • x = 0 := nsmul_continuousCohomology_two_eq_zero
    (X := TopRep.res ((V : Subgroup (AbsoluteGaloisGroup K)).subtype :
      V →* AbsoluteGaloisGroup K) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K q)))
    (fun v ↦ (kummerCoeffIncl_injective K q) ((map_nsmul _ _ _).trans
      ((unitsCoeffPow_eq_nsmul K q _).symm.trans (((kummerSequence_exact K q _).2 ⟨v, rfl⟩).trans
        (_root_.map_zero _).symm)))) x
  have hqb : q • b = 0 := by rw [← map_nsmul, hqx, _root_.map_zero]
  have hW : (resLE hWV X 2).hom b = 0 := resLE_unitsCoeff_eq_zero V W hWV hd b hqb
  have h₂ : (resLE hHV X 2).hom b = (resLE hHW X 2).hom ((resLE hWV X 2).hom b) :=
    (ConcreteCategory.congr_hom (resLE_comp_resLE hHW hWV X 2) b).symm
  rw [h₂, hW]
  exact _root_.map_zero _

/-- **Vanishing over a field with divisible multiplicative group.** Let `H` be a closed subgroup of
`G_K` and `M` a finite trivial `H`-module such that every prime `q ∣ #M` is good for `H`: the fixed
field `F` of `H` contains `μ_q` and `Fˣ` is `q`-divisible. Then `Hⁱ(H, M) = 0` for all `i ≥ 1`. -/
theorem subsingleton_continuousCohomology_of_divisible
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction H M]
    [ContinuousSMul H M] [Finite M] (htriv : ∀ (h : H) (m : M), h • m = m)
    (hM : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → IsDivisibleAt K H q) (i : ℕ) :
    Subsingleton (continuousCohomology (i + 1) (ofDiscreteModule ℤ H M)) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  refine subsingleton_continuousCohomology_of_forall_prime_card (i + 1) M htriv
    fun q hq hd A _ _ _ _ _ hA hAtriv ↦ ?_
  have : Fact q.Prime := ⟨hq⟩
  have hqK : IsUnit (q : K) := (Nat.cast_ne_zero.2 hq.ne_zero).isUnit
  match i with
  | 0 => exact subsingleton_one_of_natCard_eq hH hq (hM q hq hd) A hA hAtriv
  | 1 =>
    rw [subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq A hA hAtriv,
      ← subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq (KummerCoeff K q)
        (natCard_kummerCoeff hqK) (hM q hq hd).smul_kummerCoeff]
    exact subsingleton_two_kummerCoeff_of_divisible hH hq (hM q hq hd)
  | i + 2 =>
    have hcd : cohomologicalDimensionAt.{0} q H ≤ (2 : ℕ) :=
      (cohomologicalDimensionAt_le_of_isClosed hH).trans
        (cohomologicalDimensionAt_absoluteGaloisGroup_le_two_of_h3_kummerCoeff hqK
          (subsingleton_h3_kummerCoeff_of_isClosed hqK))
    rw [subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq A hA hAtriv]
    exact subsingleton_cohomFp_of_cohomologicalDimensionAt_le hcd (by omega)

end Local

end SectionConjecture.Standard
