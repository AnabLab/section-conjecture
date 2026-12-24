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
# The Poitou–Tate product formula for Euler characteristics

Milne, *Arithmetic Duality Theorems*, I, Remark 5.2 (b), derives `φ(M) · φ(M^D) = 1` for the
Euler quotient `φ` of `Standard/GlobalGaloisCohomology.lean` (`eulerQuotient`) from the formula
`χ(G_S, M) · χ(G_S, M^D) = ∏_{v ∈ S} χ(K_v, M)` (5.2.1) of Poitou–Tate duality. This file states
(5.2.1) (`card_continuousCohomology_galS_mul_dual_eq_local`) and carries out the rest of that
derivation (`card_euler_mul_card_euler_dual`):

* at the places over `S`, Tate's local Euler characteristic formula
  `card_continuousCohomology_one_padic`, for the completions over each prime `p ∈ S`; these exist
  (`exists_bijective_padicCompletionsMap`) and their degrees add up to `[K : ℚ]`
  (`sum_finrank_eq_finrank_of_bijective`);
* at the real places, archimedean duality `#Hom(M, μ)^c · #(1 + c) M = #M`
  (`card_fixed_internalHom_mul_card_range`), since complex conjugation inverts the roots of unity
  (`smul_rootsOfUnity_eq_inv`);
* `μ_{#M} ⊆ K_S` when every prime factor of `#M` lies in `S`
  (`fixedPoints_ramKernel_rootsOfUnity_eq_top`), so `#M^D = #M`.

The Cartier dual and the Euler quotient are defined in `Standard/GlobalGaloisCohomology.lean`,
which imports this file, so they appear here unfolded.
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

section EulerProduct

open scoped Classical

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

/-- A discrete `G_{K,S}`-module `M` as a module over `G_k`, through the decomposition map of
`ι : K̄ → k̄` (`decompHomS`). -/
noncomputable abbrev locRep {k : Type} [Field k] [Algebra K k]
    (ι : Kb →ₐ[K] AlgebraicClosure k) (S : Set ℕ) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (GalS K Kb S) M] :
    TopRep ℤ (Field.absoluteGaloisGroup k) :=
  TopRep.res (decompHomS ι S : Field.absoluteGaloisGroup k →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S) M)

set_option hygiene false in
/-- `#Hⁿ(G_{K,S}, X)`. -/
local notation "#H[" n ", " X "]" =>
  Nat.card (continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) X))

set_option hygiene false in
/-- The Cartier dual `Hom(M, μ_{#M}(K_S))` of `M`: `dualS` of
`Standard/GlobalGaloisCohomology.lean`, which imports the present file. -/
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)))

set_option hygiene false in
/-- `#Hⁿ(K_v, M)` at the place of `K` given by `ι p i`. -/
local notation "#HL[" n ", " p ", " i "]" =>
  Nat.card (continuousCohomology n (locRep K Kb (ι p i) S M))

/-- **Standard result.** The Poitou–Tate product formula for Euler characteristics. Let `K` be
a number field, `S` a finite set of rational primes, `M` a finite discrete `G_{K,S}`-module whose
order is divisible only by primes in `S`, and `M^D = Hom(M, μ)` its Cartier dual. For each prime
`p ∈ S` let the `L_{p,i}` be the completions of `K` at the places over `p`
(`padicCompletionsMap` bijective), with `ι p i : K̄ → L̄_{p,i}` over `K`, and for each real
place `v` let `c v` be a complex conjugation at `v`, as in `card_continuousCohomology_one_galS`.
Then `χ(G_S, M) · χ(G_S, M^D) = ∏_{v ∈ S} χ(K_v, M)`, where `χ = #H⁰ · #H² / #H¹`, the product
runs over the places above `S` and the archimedean places, and at a real place `v`,
`χ(K_v, M) = #Ĥ⁰(G_v, M) = #M^{c v} / #(1 + c v) M`, while `χ(K_v, M) = 1` at a complex place.
The identity is stated with the denominators cleared.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Remark 5.2 (b),
formula (5.2.1), p. 68: all groups in the nine-term Poitou–Tate sequence (Theorem 4.10) are
finite, and the alternating product of their orders is one. The sequence is also J. Neukirch,
A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, (8.6.10).
Needs further decomposition. Searched Mathlib, TauCeti, openai/math and
ClassFieldTheory: no dependency has Poitou–Tate duality for `G_S`. -/
theorem card_continuousCohomology_galS_mul_dual_eq_local (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (padicCompletionsMap p K (Lw p)))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) :
    #H[0, M] * #H[2, M] * (#H[0, MD] * #H[2, MD]) * (∏ p, ∏ i, #HL[1, p, i]) *
        ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) =
      #H[1, M] * #H[1, MD] * (∏ p, ∏ i, #HL[0, p, i] * #HL[2, p, i]) *
        ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card {m : M // (c v : GalS K Kb S) • m = m} := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  obtain ⟨_, _, _, _, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    exists_poitouTate_sequence K Kb S c (fun v ↦ (hc v).1 v.2) M hS I Lw hL ι
  have hseq := AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact f₁ f₂ f₃ f₄ f₅ f₆
    f₇ f₈ h₁ h₂.addMonoidHom_ker_eq.symm h₃.addMonoidHom_ker_eq.symm h₄.addMonoidHom_ker_eq.symm
    h₅.addMonoidHom_ker_eq.symm h₆.addMonoidHom_ker_eq.symm h₇.addMonoidHom_ker_eq.symm
    h₈.addMonoidHom_ker_eq.symm h₉
  -- The duals.
  have hdual (X : Type) [AddCommGroup X] [Finite X] :
      Nat.card (X →+ Additive (rootsOfUnity (Nat.card X) Kb)) = Nat.card X :=
    card_addMonoidHom_rootsOfUnity Kb fun _ ↦ card_nsmul_eq_zero'
  have hn0 : Nat.card M ≠ 0 := Nat.card_pos.ne'
  let e : FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)) ≃+
      Additive (rootsOfUnity (Nat.card M) Kb) :=
    (AddEquiv.addSubgroupCongr
      (fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb (S : Set ℕ) hn0 hS)).trans
      AddSubgroup.topEquiv
  have : Finite MD := Nat.finite_of_card_ne_zero <| by
    rw [card_internalHom_of_addEquiv e fun _ ↦ card_nsmul_eq_zero']
    exact hn0
  have : Finite (continuousCohomology 0 (ofDiscreteModule ℤ (GalS K Kb S) MD)) :=
    have : Finite (ofDiscreteModule ℤ (GalS K Kb S) MD) := inferInstanceAs (Finite MD)
    Finite.of_injective _
      (ConcreteCategory.bijective_of_isIso (ContinuousCohomology.zeroIso _).hom).injective
  -- Complex conjugation is an involution.
  have hcc (v : {v : NumberField.InfinitePlace K // v.IsReal}) (m : M) :
      (c v : GalS K Kb S) • (c v : GalS K Kb S) • m = m := by
    obtain ⟨ψ, -, hψ⟩ := (hc v).1 v.2
    have hsq : c v * c v = 1 :=
      AlgEquiv.ext fun x ↦ ψ.injective (by rw [AlgEquiv.mul_apply, hψ, hψ, Complex.conj_conj]; rfl)
    rw [← mul_smul, ← QuotientGroup.mk_mul, hsq, QuotientGroup.mk_one, one_smul]
  have hH1 : ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
      Nat.card (involutionH1 (c v : GalS K Kb S) M) =
        ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card (involutionTateH0 (c v : GalS K Kb S) M) :=
    Fintype.prod_congr _ _ fun v ↦ card_involutionH1_eq (hcc v)
  have hF : ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
      Nat.card {m : M // (c v : GalS K Kb S) • m = m} =
        (∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card (involutionTateH0 (c v : GalS K Kb S) M)) *
        ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) := by
    rw [← Finset.prod_mul_distrib]
    exact Fintype.prod_congr _ _ fun v ↦ (card_involutionTateH0_mul_card_range (hcc v)).symm
  have hR : 0 < ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
      Nat.card (involutionTateH0 (c v : GalS K Kb S) M) :=
    Finset.prod_pos fun v _ ↦ Nat.card_pos
  simp only [Nat.card_prod, Nat.card_pi, hdual, hH1] at hseq
  simp only [Finset.prod_mul_distrib]
  rw [hF]
  refine Nat.eq_of_mul_eq_mul_right hR ?_
  have key := congrArg (· * ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
    Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m)) hseq
  convert key using 1 <;> ring

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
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

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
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

/-- **The Euler quotients of `M` and of its Cartier dual multiply to one**, in the form
`#H⁰ · #H² · (#M)^{[K:ℚ]}` of `M` and `M^D` against `#H¹ · ∏_{v | ∞} #M^{c v}` of `M` and `M^D`.
This is Milne, *Arithmetic Duality Theorems*, I, Remark 5.2 (b): the Poitou–Tate product formula
`card_continuousCohomology_galS_mul_dual_eq_local`, evaluated by the local Euler characteristic
formula `card_continuousCohomology_one_padic` at the places over `S`, the sum of the local degrees
(`sum_finrank_eq_finrank_of_bijective`), and archimedean duality
(`card_fixed_internalHom_mul_card_range`). -/
theorem card_euler_mul_card_euler_dual (S : Finset ℕ)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) :
    #H[0, M] * #H[2, M] * Nat.card M ^ Module.finrank ℚ K *
        (#H[0, MD] * #H[2, MD] * Nat.card MD ^ Module.finrank ℚ K) =
      #H[1, M] * (∏ v, Nat.card {m : M // (c v : GalS K Kb S) • m = m}) *
        (#H[1, MD] * ∏ v, Nat.card {φ : MD // (c v : GalS K Kb S) • φ = φ}) := by
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have hn0 : Nat.card M ≠ 0 := Nat.card_pos.ne'
  have hnM (m : M) : Nat.card M • m = 0 := card_nsmul_eq_zero'
  -- The coefficients `μ_{#M}(K_S)` are all of `μ_{#M}(K̄)`.
  let e : FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)) ≃+
      Additive (rootsOfUnity (Nat.card M) Kb) :=
    (AddEquiv.addSubgroupCongr
      (fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb (S : Set ℕ) hn0 hS)).trans
      AddSubgroup.topEquiv
  have hMD : Nat.card MD = Nat.card M := card_internalHom_of_addEquiv e hnM
  -- Archimedean duality at the real places.
  have hreal (v : {v : NumberField.InfinitePlace K // v.IsReal}) :
      Nat.card {φ : MD // (c v : GalS K Kb S) • φ = φ} *
        Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) = Nat.card M := by
    obtain ⟨ψ, -, hψ⟩ := (hc v).1 v.2
    refine card_fixed_internalHom_mul_card_range e hnM fun y ↦ ?_
    apply Subtype.ext
    rw [coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup,
      AddSubgroup.coe_neg]
    apply Additive.toMul.injective
    change c v • (y : Additive (rootsOfUnity (Nat.card M) Kb)).toMul =
      ((y : Additive (rootsOfUnity (Nat.card M) Kb)).toMul)⁻¹
    exact smul_rootsOfUnity_eq_inv K Kb hψ hn0 _
  -- The complex places contribute `#M`.
  have hsplit (X : Type) [AddCommGroup X] [DistribMulAction (GalS K Kb S) X] :
      ∏ v, Nat.card {x : X // (c v : GalS K Kb S) • x = x} =
        (∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card {x : X // (c v : GalS K Kb S) • x = x}) *
          Nat.card X ^ NumberField.InfinitePlace.nrComplexPlaces K := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : NumberField.InfinitePlace K ↦ v.IsReal)]
    congr 1
    have h1 (v : {v : NumberField.InfinitePlace K // ¬ v.IsReal}) :
        Nat.card {x : X // (c v : GalS K Kb S) • x = x} = Nat.card X := by
      rw [(hc v).2 (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp v.2)]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ one_smul _ x)
    rw [Fintype.prod_congr _ (fun _ ↦ Nat.card X) h1, Finset.prod_const, Finset.card_univ]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦
      NumberField.InfinitePlace.not_isReal_iff_isComplex)
  -- The completions over the primes of `S`.
  choose I hI Lw hF hC hK hQ hfd hbij using
    fun p : S.filter Nat.Prime ↦ exists_bijective_padicCompletionsMap (p : ℕ) K
  let ι (p : S.filter Nat.Prime) (i : I p) : Kb →ₐ[K] AlgebraicClosure (Lw p i) :=
    IsAlgClosed.lift
  have hPT := card_continuousCohomology_galS_mul_dual_eq_local K Kb S c hc M hS I Lw hbij ι
  have hfin (p : S.filter Nat.Prime) (i : I p) :
      IsFiniteDiscrete (Lw p i) (locRep K Kb (ι p i) S M) :=
    ⟨inferInstanceAs (Finite M), inferInstanceAs (DiscreteTopology M), by
      change Continuous fun x : Field.absoluteGaloisGroup (Lw p i) × M ↦
        decompHomS (ι p i) (S : Set ℕ) x.1 • x.2
      exact continuous_smul.comp
        ((decompHomS (ι p i) (S : Set ℕ)).continuous.prodMap continuous_id)⟩
  -- Tate's local Euler characteristic formula and the sum of the local degrees.
  have hloc : ∏ p, ∏ i, #HL[1, p, i] =
      (∏ p, ∏ i, #HL[0, p, i] * #HL[2, p, i]) * Nat.card M ^ Module.finrank ℚ K := by
    have h (p : S.filter Nat.Prime) (i : I p) : #HL[1, p, i] = #HL[0, p, i] * #HL[2, p, i] *
        ((p : ℕ) ^ padicValNat p (Nat.card M)) ^ Module.finrank ℚ_[p] (Lw p i) := by
      rw [← pow_mul, mul_comm (padicValNat _ _)]
      exact card_continuousCohomology_one_padic p (Lw p i) _ (hfin p i)
    have h' (p : S.filter Nat.Prime) : ∏ i, #HL[1, p, i] =
        (∏ i, #HL[0, p, i] * #HL[2, p, i]) *
          ((p : ℕ) ^ padicValNat p (Nat.card M)) ^ Module.finrank ℚ K := by
      rw [Fintype.prod_congr _ _ (h p), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        sum_finrank_eq_finrank_of_bijective (hbij p)]
    rw [Fintype.prod_congr _ _ h', Finset.prod_mul_distrib, Finset.prod_pow,
      prod_pow_padicValNat_eq hn0 hS]
  have hP : 0 < ∏ p, ∏ i, #HL[0, p, i] * #HL[2, p, i] := by
    refine Finset.prod_pos fun p _ ↦ Finset.prod_pos fun i _ ↦ Nat.mul_pos ?_ ?_ <;>
    · have := finite_continuousCohomology_padic p (Lw p i) _ (hfin p i)
      exact Nat.card_pos
  have hb : 0 < ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
      Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) :=
    Finset.prod_pos fun v _ ↦ by
      have : Nonempty (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) := ⟨⟨_, 0, rfl⟩⟩
      exact Nat.card_pos
  -- Cancel the nonarchimedean factors.
  rw [hloc] at hPT
  have h1 : #H[0, M] * #H[2, M] * (#H[0, MD] * #H[2, MD]) * Nat.card M ^ Module.finrank ℚ K *
      ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
        Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) =
      #H[1, M] * #H[1, MD] * ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
        Nat.card {m : M // (c v : GalS K Kb S) • m = m} := by
    refine Nat.eq_of_mul_eq_mul_right hP ?_
    linarith [hPT]
  have harch : (∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
      Nat.card {φ : MD // (c v : GalS K Kb S) • φ = φ}) *
        ∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m) =
      Nat.card M ^ NumberField.InfinitePlace.nrRealPlaces K := by
    rw [← Finset.prod_mul_distrib, Fintype.prod_congr _ _ hreal, Finset.prod_const,
      Finset.card_univ]
  have hd := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hsplit M, hsplit MD, hMD]
  refine Nat.eq_of_mul_eq_mul_right hb ?_
  calc _ = #H[0, M] * #H[2, M] * (#H[0, MD] * #H[2, MD]) * Nat.card M ^ Module.finrank ℚ K *
        (∏ v : {v : NumberField.InfinitePlace K // v.IsReal},
          Nat.card (Set.range fun m : M ↦ m + (c v : GalS K Kb S) • m)) *
        Nat.card M ^ Module.finrank ℚ K := by ring
    _ = _ := by
      rw [h1, ← hd, pow_add, ← harch]
      ring

end EulerProduct

end SectionConjecture.Standard
