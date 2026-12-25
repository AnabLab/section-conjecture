import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.LocalGaloisCohomology
import SectionConjecture.PartI.CyclotomicGalS
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RingTheory.RootsOfUnity.Action
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Algebra.Algebra.Hom.Rat
import SectionConjecture.Standard.PoitouTateSequence

/-!
# Counting duals, roots of unity in `K_S`, and the completions above a prime

Results on finite Galois modules over a number field `K`, used with the Poitou–Tate statements of
`Standard/PoitouTateSequence.lean`:

* `#Hom(A, μ_n(K̄)) = #A` for `A` killed by `n` (`card_addMonoidHom_rootsOfUnity`), and
  archimedean duality `#Hom(M, μ)^c · #(1 + c) M = #M` (`card_fixed_internalHom_mul_card_range`);
* `μ_n ⊆ K_S` when every prime factor of `n` lies in `S`
  (`fixedPoints_ramKernel_rootsOfUnity_eq_top`);
* the completions of `K` over a prime `p` exist (`exists_bijective_padicCompletionsMap`), and
  their degrees add up to `[K : ℚ]` (`sum_finrank_eq_finrank_of_bijective`);
* complex conjugation inverts the roots of unity (`smul_rootsOfUnity_eq_inv`), and
  `∏_{p ∈ S} p ^ {v_p(n)} = n` when the prime factors of `n` lie in `S`
  (`prod_pow_padicValNat_eq`).
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology

section Duality

variable (Kb : Type) [Field Kb] [IsAlgClosed Kb] [CharZero Kb]

/-- `#Hom(A, μ_n(K̄)) = #A` for a finite abelian group `A` killed by `n`. -/
theorem card_addMonoidHom_rootsOfUnity {A : Type*} [AddCommGroup A] [Finite A] {n : ℕ}
    (hn : ∀ a : A, n • a = 0) :
    Nat.card (A →+ Additive (rootsOfUnity n Kb)) = Nat.card A := by
  have hexp : Monoid.exponent (Multiplicative A) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero (Monoid.exponent (Multiplicative A) : Kb) := ⟨Nat.cast_ne_zero.mpr hexp⟩
  rw [show Nat.card A = Nat.card (Multiplicative A) from rfl,
    ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) Kb]
  refine Nat.card_congr (AddMonoidHom.toMultiplicativeLeft.trans ?_)
  exact
    { toFun := fun f ↦ (rootsOfUnity n Kb).subtype.comp f
      invFun := fun g ↦ g.codRestrict _ fun x ↦ by
        rw [mem_rootsOfUnity, ← map_pow]
        convert map_one g
        exact hn x.toAdd
      left_inv := fun f ↦ by ext; rfl
      right_inv := fun g ↦ by ext; rfl }

variable {Kb}

/-- `#Hom(A, N) = #A` for `N ≅ μ_n(K̄)` and a finite abelian group `A` killed by `n`. -/
theorem card_addMonoidHom_of_addEquiv {A N : Type*} [AddCommGroup A] [Finite A] [AddCommGroup N]
    {n : ℕ} (e : N ≃+ Additive (rootsOfUnity n Kb)) (hn : ∀ a : A, n • a = 0) :
    Nat.card (A →+ N) = Nat.card A := by
  rw [← card_addMonoidHom_rootsOfUnity Kb hn]
  exact Nat.card_congr
    { toFun := fun f ↦ e.toAddMonoidHom.comp f
      invFun := fun g ↦ e.symm.toAddMonoidHom.comp g
      left_inv := fun f ↦ by ext; simp
      right_inv := fun g ↦ by ext; simp }

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [DistribMulAction G M]
  {N : Type*} [AddCommGroup N] [DistribMulAction G N]

omit [Group G] [DistribMulAction G M] [DistribMulAction G N] in
/-- `#Hom(M, N) = #M` for `N ≅ μ_n(K̄)` and a finite module `M` killed by `n`. -/
theorem card_internalHom_of_addEquiv [Finite M] {n : ℕ}
    (e : N ≃+ Additive (rootsOfUnity n Kb)) (hn : ∀ m : M, n • m = 0) :
    Nat.card (InternalHom G M N) = Nat.card M := by
  rw [← card_addMonoidHom_of_addEquiv e hn]
  exact Nat.card_congr
    { toFun := InternalHom.toAddMonoidHom
      invFun := InternalHom.of G
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Archimedean duality** (Milne, *Arithmetic Duality Theorems*, I, Theorem 2.13, in the
form used in Remark 5.2). Let `c` act on `N ≅ μ_n` by inversion, and let `M` be a finite
module killed by `n`. The `c`-fixed homomorphisms `M → N` are those killing `(1 + c) M`, so
`#Hom(M, N)^c · #(1 + c) M = #M`. -/
theorem card_fixed_internalHom_mul_card_range [Finite M] {n : ℕ}
    (e : N ≃+ Additive (rootsOfUnity n Kb)) (hn : ∀ m : M, n • m = 0) {c : G}
    (hc : ∀ y : N, c • y = -y) :
    Nat.card {φ : InternalHom G M N // c • φ = φ} *
        Nat.card (Set.range fun m : M ↦ m + c • m) = Nat.card M := by
  let R : AddSubgroup M := (AddMonoidHom.id M + DistribSMul.toAddMonoidHom M c).range
  have hR : Nat.card (Set.range fun m : M ↦ m + c • m) = Nat.card R := by
    have : (R : Set M) = Set.range fun m : M ↦ m + c • m := by
      rw [AddMonoidHom.coe_range]
      rfl
    rw [← this]
    rfl
  have hfix (φ : InternalHom G M N) : c • φ = φ ↔ ∀ r ∈ R, φ.toAddMonoidHom r = 0 := by
    rw [InternalHom.smul_eq_self_iff]
    constructor
    · rintro h _ ⟨m, rfl⟩
      change φ.toAddMonoidHom (m + c • m) = 0
      rw [map_add, h, hc, add_neg_cancel]
    · intro h m
      rw [hc]
      exact eq_neg_of_add_eq_zero_right (by rw [← map_add]; exact h _ ⟨m, rfl⟩)
  have hq : ∀ x : M ⧸ R, n • x = 0 := by
    rintro ⟨m⟩
    exact congrArg (QuotientAddGroup.mk (s := R)) (hn m) |>.trans rfl
  have hcard : Nat.card {φ : InternalHom G M N // c • φ = φ} = Nat.card (M ⧸ R →+ N) := by
    refine Nat.card_congr
      { toFun := fun φ ↦ QuotientAddGroup.lift R φ.1.toAddMonoidHom ((hfix φ.1).mp φ.2)
        invFun := fun f ↦ ⟨InternalHom.of G (f.comp (QuotientAddGroup.mk' R)),
          (hfix _).mpr fun r hr ↦ by
            change f (QuotientAddGroup.mk' R r) = 0
            rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff r).mpr hr, map_zero]⟩
        left_inv := fun φ ↦ by ext; rfl
        right_inv := fun f ↦ by ext x; rfl }
  rw [hcard, card_addMonoidHom_of_addEquiv e hq, hR,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]

end Duality

section RootsOfUnity

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb]

/-- **Inertia outside `n` fixes `μ_n`**: the `n`-th roots of unity stay distinct in a residue
field of characteristic prime to `n`. This is `inertia_fix_rootOfUnity` for an arbitrary
order. -/
theorem inertia_fix_rootsOfUnity {W : ValuationSubring Kb} {n : ℕ} (hn : n ≠ 0)
    (hW : ∀ q : ℕ, q.Prime → q ∣ n → ringChar (IsLocalRing.ResidueField W) ≠ q)
    {τ : W.decompositionSubgroup K} (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W) {t : Kb}
    (ht : t ^ n = 1) : (τ : Kb ≃ₐ[K] Kb) t = t := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at ht
    exact zero_ne_one ht
  -- A root of unity `s` lies in `W`.
  have hmem {s : Kb} (hs : s ^ n = 1) : s ∈ W := by
    rcases W.mem_or_inv_mem s with h | h
    · exact h
    · have hs0 : s ≠ 0 := by
        rintro rfl
        rw [zero_pow hn] at hs
        exact zero_ne_one hs
      have : s = s⁻¹ ^ (n - 1) := by
        rw [inv_pow]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), hs]
      rw [this]
      exact pow_mem h _
  set σ : Kb ≃ₐ[K] Kb := τ.1
  set u := σ t * t⁻¹ with hu
  have hun : u ^ n = 1 := by
    rw [hu, mul_pow, ← map_pow, ht, map_one, inv_pow, ht, inv_one, mul_one]
  -- `u` reduces to `1`.
  have hres : IsLocalRing.residue W ⟨u, hmem hun⟩ = 1 := by
    have hτ' : ∀ x : IsLocalRing.ResidueField W, τ • x = x := fun x =>
      congrArg (fun f : IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W => f x) hτ
    have htW : t ∈ W := hmem ht
    have htiW : t⁻¹ ∈ W := hmem (by rw [inv_pow, ht, inv_one])
    have h1 : (⟨u, hmem hun⟩ : W) = (τ • (⟨t, htW⟩ : W)) * ⟨t⁻¹, htiW⟩ := rfl
    have h2 : (⟨t, htW⟩ : W) * ⟨t⁻¹, htiW⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ht0)
    rw [h1, map_mul, IsLocalRing.ResidueField.residue_smul, hτ', ← map_mul, h2, map_one]
  by_contra hne
  have hu1 : u ≠ 1 := by
    intro h
    apply hne
    rw [hu, mul_inv_eq_one₀ ht0] at h
    exact h
  -- Otherwise `u` is a primitive `m`-th root of unity for some `1 < m ∣ n`.
  set m := orderOf u
  have hm : m ∣ n := orderOf_dvd_of_pow_eq_one hun
  have hm0 : m ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hm))
  have hm1 : 1 < m := by
    have : m ≠ 1 := fun h => hu1 (orderOf_eq_one_iff.mp h)
    omega
  have hprim : IsPrimitiveRoot u m := IsPrimitiveRoot.orderOf u
  have hsum : ∑ i ∈ Finset.range m, u ^ i = 0 := hprim.geom_sum_eq_zero hm1
  have hsumW : ∑ i ∈ Finset.range m, (⟨u, hmem hun⟩ : W) ^ i = 0 := by
    apply Subtype.ext
    simpa using hsum
  have hchar : ((m : ℕ) : IsLocalRing.ResidueField W) = 0 := by
    have := congrArg (IsLocalRing.residue W) hsumW
    rw [map_sum, map_zero] at this
    simpa only [map_pow, hres, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] using this
  have hdvd : ringChar (IsLocalRing.ResidueField W) ∣ n :=
    ((ringChar.spec _ m).mp hchar).trans hm
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField W)
      (ringChar (IsLocalRing.ResidueField W)) with h | h
  · exact hW _ h hdvd rfl
  · rw [h] at hdvd
    exact hn (Nat.eq_zero_of_zero_dvd hdvd)

variable (K Kb) [IsAlgClosure K Kb]

/-- If every prime factor of `n` lies in `S`, the fixed field `K_S` of `ramKernel K Kb S`
contains `μ_n(K̄)`: the invariants of `ramKernel` in `μ_n(K̄)` are everything. -/
theorem fixedPoints_ramKernel_rootsOfUnity_eq_top (S : Set ℕ) {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) :
    FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity n Kb)) = ⊤ := by
  let T : Subgroup Gal(Kb/K) :=
    (MulAction.toPermHom Gal(Kb/K) (Additive (rootsOfUnity n Kb))).ker
  have hT (σ : Gal(Kb/K))
      (h : ∀ ζ : rootsOfUnity n Kb, σ ((ζ : Kbˣ) : Kb) = ((ζ : Kbˣ) : Kb)) : σ ∈ T := by
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun x ↦ ?_)
    change σ • x = x
    exact Additive.toMul.injective (Subtype.ext (Units.ext (h x.toMul)))
  -- `T` contains the fixing group of `K(μ_n)`, which is open.
  have : NeZero n := ⟨hn⟩
  let E := IntermediateField.adjoin K (Set.range fun ζ : rootsOfUnity n Kb ↦ ((ζ : Kbˣ) : Kb))
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hopen : IsOpen (T : Set Gal(Kb/K)) := by
    refine Subgroup.isOpen_mono (fun σ hσ ↦ hT σ fun ζ ↦ ?_) E.fixingSubgroup_isOpen
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (IntermediateField.subset_adjoin _ _ ⟨ζ, rfl⟩)
  have hle : ramKernel K Kb S ≤ T := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_of_isOpen _ hopen)
    refine Subgroup.normalClosure_le_normal ?_
    rintro σ ⟨W, hW, τ, hτ, rfl⟩
    refine hT _ fun ζ ↦ inertia_fix_rootsOfUnity hn (fun q hq hqn h ↦ hW (h ▸ hS q hq hqn)) hτ ?_
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp ζ.2, Units.val_one]
  refine eq_top_iff.mpr fun x _ σ ↦ ?_
  have := hle σ.2
  exact congrArg (fun f : Equiv.Perm (Additive (rootsOfUnity n Kb)) ↦ f x)
    (MonoidHom.mem_ker.mp this)

end RootsOfUnity

section Completions

open scoped TensorProduct

/-- The canonical `ℚ`-algebra structures form a tower. -/
local instance isScalarTower_rat (A B : Type*) [Field A] [CharZero A] [Field B] [CharZero B]
    [Algebra A B] : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun x ↦ (map_ratCast (algebraMap A B) x).symm

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharZero L] {I : Type} (Lw : I → Type)
  [∀ i, Field (Lw i)] [∀ i, CharZero (Lw i)] [∀ i, Algebra L (Lw i)]
  [∀ i, Algebra ℚ_[p] (Lw i)]

/-- The canonical map `ℚ_p ⊗_ℚ L → ∏ᵢ L_i`. It is bijective exactly when the `L_i` are the
completions of `L` at the places over `p`, each once. This is `completionsMap` of
`Standard/PoitouTate.lean`, which imports the present file. -/
noncomputable def padicCompletionsMap : ℚ_[p] ⊗[ℚ] L →ₐ[ℚ] (∀ i, Lw i) :=
  AlgHom.pi fun i ↦ Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw i)).toRatAlgHom
    (algebraMap L (Lw i)).toRatAlgHom

variable {p L Lw}

/-- **The local degrees add up to the global degree**: if `ℚ_p ⊗_ℚ L → ∏ᵢ L_i` is bijective,
then `∑ᵢ [L_i : ℚ_p] = [L : ℚ]`. The map is `ℚ_p`-linear. -/
theorem sum_finrank_eq_finrank_of_bijective [FiniteDimensional ℚ L] [Fintype I]
    [∀ i, FiniteDimensional ℚ_[p] (Lw i)] (h : Function.Bijective (padicCompletionsMap p L Lw)) :
    ∑ i, Module.finrank ℚ_[p] (Lw i) = Module.finrank ℚ L := by
  -- instance search for `Nontrivial ℚ_[p]` times out in this import closure
  have : Nontrivial ℚ_[p] := (inferInstance : Field ℚ_[p]).toNontrivial
  have : StrongRankCondition ℚ_[p] := commRing_strongRankCondition ℚ_[p]
  let g : ℚ_[p] ⊗[ℚ] L →ₗ[ℚ_[p]] (∀ i, Lw i) :=
    (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℚ_[p] (∀ i, Lw i))
      (AlgHom.pi fun i ↦ (algebraMap L (Lw i)).toRatAlgHom)).toLinearMap
  have hg (z : ℚ_[p] ⊗[ℚ] L) : g z = padicCompletionsMap p L Lw z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a x => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  have hbij : Function.Bijective g := (funext hg : ⇑g = _) ▸ h
  rw [← Module.finrank_pi_fintype, ← (LinearEquiv.ofBijective g hbij).finrank_eq,
    Module.finrank_baseChange]

variable (p L)

/-- **The completions over `p` exist**: `ℚ_p ⊗_ℚ L` is a finite reduced `ℚ_p`-algebra, so it is
the product of its residue fields at its finitely many maximal ideals. -/
theorem exists_bijective_padicCompletionsMap [NumberField L] :
    ∃ (I : Type) (_ : Fintype I) (Lw : I → Type) (_ : ∀ i, Field (Lw i))
      (_ : ∀ i, CharZero (Lw i)) (_ : ∀ i, Algebra L (Lw i)) (_ : ∀ i, Algebra ℚ_[p] (Lw i)),
      (∀ i, FiniteDimensional ℚ_[p] (Lw i)) ∧ Function.Bijective (padicCompletionsMap p L Lw) := by
  let R := ℚ_[p] ⊗[ℚ] L
  let : Algebra L R := Algebra.TensorProduct.rightAlgebra
  have : IsArtinianRing R := IsArtinianRing.of_finite ℚ_[p] R
  have : Algebra.FormallyUnramified ℚ L := Algebra.FormallyUnramified.of_isSeparable ℚ L
  have : IsReduced R := Algebra.FormallyUnramified.isReduced_of_field ℚ_[p] R
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) :=
    have := m.isMaximal
    Ideal.Quotient.field _
  have (m : MaximalSpectrum R) : CharZero (R ⧸ m.asIdeal) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (R ⧸ m.asIdeal)).injective
  refine ⟨MaximalSpectrum R, Fintype.ofFinite _, fun m ↦ R ⧸ m.asIdeal, inferInstance,
    inferInstance, fun m ↦ inferInstance, fun m ↦ inferInstance, fun m ↦ inferInstance, ?_⟩
  have h (z : R) : padicCompletionsMap p L (fun m : MaximalSpectrum R ↦ R ⧸ m.asIdeal) z =
      IsArtinianRing.equivPi R z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a x =>
      funext m
      rw [IsArtinianRing.equivPi_apply]
      change Ideal.Quotient.mk _ (a ⊗ₜ[ℚ] (1 : L)) * Ideal.Quotient.mk _ ((1 : ℚ_[p]) ⊗ₜ[ℚ] x) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  exact (funext h : ⇑(padicCompletionsMap p L _) = _) ▸ (IsArtinianRing.equivPi R).bijective

end Completions

section Auxiliary

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb]

/-- Complex conjugation `σ`, transported along `ψ : K̄ → ℂ`, inverts the roots of unity. -/
theorem smul_rootsOfUnity_eq_inv {σ : Gal(Kb/K)} {ψ : Kb →+* ℂ}
    (hψ : ∀ x, ψ (σ x) = starRingEnd ℂ (ψ x)) {n : ℕ} (hn : n ≠ 0) (ζ : rootsOfUnity n Kb) :
    σ • ζ = ζ⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change σ ((ζ : Kbˣ) : Kb) = (((ζ : Kbˣ)⁻¹ : Kbˣ) : Kb)
  apply ψ.injective
  have hz : ψ ((ζ : Kbˣ) : Kb) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp ζ.2, Units.val_one,
      map_one]
  rw [hψ, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hn),
    Units.val_inv_eq_inv_val, map_inv₀]

/-- `∏_{p ∈ S prime} p ^ {v_p(n)} = n` when every prime factor of `n` lies in `S`. -/
theorem prod_pow_padicValNat_eq {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) :
    ∏ p : S.filter Nat.Prime, (p : ℕ) ^ padicValNat p n = n := by
  rw [Finset.prod_coe_sort (S.filter Nat.Prime) (fun p ↦ p ^ padicValNat p n)]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod, Nat.support_factorization]
  symm
  refine (Finset.prod_congr rfl fun q hq ↦ ?_).trans (Finset.prod_subset (fun q hq ↦ ?_) ?_)
  · rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hq)]
  · exact Finset.mem_filter.mpr ⟨hS q (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq), Nat.prime_of_mem_primeFactors hq⟩
  · intro q hq hq'
    rw [padicValNat.eq_zero_of_not_dvd fun h ↦ hq' (Nat.mem_primeFactors.mpr
      ⟨(Finset.mem_filter.mp hq).2, h, hn⟩), pow_zero]

end Auxiliary

end SectionConjecture.Standard
