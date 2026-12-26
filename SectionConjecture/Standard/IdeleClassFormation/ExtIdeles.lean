import SectionConjecture.Standard.ExtInflation
import SectionConjecture.Standard.ExtLocalization
import SectionConjecture.Standard.FiniteLocalDualityTwo
import SectionConjecture.Standard.IdeleClassFormation.CoinducedFamily
import SectionConjecture.Standard.IdeleClassFormation.IdeleFunctions
import SectionConjecture.Standard.IdeleClassFormation.PlaceMaps
import SectionConjecture.Standard.LocalUnitsKernel

/-!
# `Ext` into the `S`-idèles as a product of local `Ext` groups

Let `K` be a number field, `S` a finite set of primes, `M` a finite discrete `G_S`-module of odd
order with prime factors in `S`, and `M^D` its Cartier dual. We prove
`Extʳ_{G_S}(M^D, J_S) ≅ ∏_{p,i} Extʳ_{G_{L_{p,i}}}(M^D, (L̄_{p,i})ˣ)` for `r ≥ 1`
(`bijective_extRes_ideles`), where the `L_{p,i}` are the completions of `K` above the primes of `S`.

`J_S` is the product of the modules coinduced along `G_{K_v} → G_S` from the units of `K̄_v`, for
the places `v` above `S ∪ {∞}` (`existsUnique_ideles`). So
`DiscreteMod.bijective_extRes_of_coinduced` applies, once multiplication
by `n = #M` is bijective on `Hⁱ(ker (G_{K_v} → G_S), K̄_vˣ)`, `i ≥ 1`.

* At `v ∣ p ∈ S` this holds because `K_S` contains the roots of unity of `q`-power order for all
  `q ∣ n` (`bijective_nsmul_continuousCohomology_ker_decompHomS`). The units of the fixed field of
  the kernel need not be divisible for this.
* At `v ∣ ∞` the group has order at most `2` and `n` is odd (`bijective_nsmul_of_card_dvd_two`). For
  the same reason the archimedean `Ext` groups vanish (`subsingleton_ext_of_card_dvd_two`).
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian PartI TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped TensorProduct

section LocalUnits

variable (L : Type) [Field L]

/-- The units `(Lˢ)ˣ`, written additively, as a discrete module for `G_L = Gal(L̄/L)`: the module
of `TauCeti.ClassFieldTheory.unitsRep`. -/
def LocalUnits : Type := UnitsCoeff L

noncomputable instance : AddCommGroup (LocalUnits L) :=
  inferInstanceAs (AddCommGroup (UnitsCoeff L))

instance : TopologicalSpace (LocalUnits L) := ⊥

instance : DiscreteTopology (LocalUnits L) := ⟨rfl⟩

noncomputable instance : DistribMulAction (Field.absoluteGaloisGroup L) (LocalUnits L) :=
  DistribMulAction.compHom (UnitsCoeff L)
    (absoluteGaloisGroupRestrictEquiv L : Field.absoluteGaloisGroup L →* AbsoluteGaloisGroup L)

instance : ContinuousSMul (Field.absoluteGaloisGroup L) (LocalUnits L) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦
    (stabilizer_isOpen (AbsoluteGaloisGroup L) (show UnitsCoeff L from x)).preimage
      (absoluteGaloisGroupRestrictEquiv L).continuous

theorem ofDiscreteModule_localUnits :
    ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) (LocalUnits L) = unitsRep L := rfl

/-- The units of a separably closed field of characteristic zero are divisible. -/
theorem exists_nsmul_eq_localUnits [CharZero L] {n : ℕ} (hn : n ≠ 0) (y : LocalUnits L) :
    ∃ y₀ : LocalUnits L, n • y₀ = y := by
  have : NeZero (n : SeparableClosure L) :=
    ⟨by rw [← map_natCast (algebraMap L _)]; simpa using hn⟩
  let u : (SeparableClosure L)ˣ := (show UnitsCoeff L from y).toMul
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (u : SeparableClosure L) n
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact u.ne_zero hz.symm
  exact ⟨(Additive.ofMul (Units.mk0 z hz0) : UnitsCoeff L),
    congrArg (Additive.ofMul : _ → UnitsCoeff L) (Units.ext
      ((Units.val_pow_eq_pow_val (Units.mk0 z hz0) n).trans hz))⟩

end LocalUnits

section Kernel

variable {K : Type} [Field K] [NumberField K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] {S : Set ℕ} {p : ℕ} [Fact p.Prime]
  {L : Type} [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]

private lemma bijective_nsmul_of_bijective {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (f : A → B) (hf : Function.Bijective f) {n : ℕ} (hfn : ∀ a, f (n • a) = n • f a)
    (hA : Function.Bijective fun a : A ↦ n • a) :
    Function.Bijective fun b : B ↦ n • b := by
  refine (Function.Bijective.of_comp_iff _ hf).1 ?_
  have h : (fun b : B ↦ n • b) ∘ f = f ∘ fun a : A ↦ n • a :=
    funext fun a ↦ (hfn a).symm
  rw [h]
  exact hf.comp hA

omit [NumberField K] in
/-- Let `L` be a completion of `K` at a place above a prime number and `N = ker (G_L → G_S)`, the
absolute Galois group of `(K_S)_𝔭`. If the prime factors of `n` lie in `S`, multiplication by `n`
is bijective on `Hⁱ(N, (Lˢ)ˣ)` for `i ≥ 1`, because `K_S` contains the roots of unity of `q`-power
order for every `q ∈ S`. -/
theorem bijective_nsmul_continuousCohomology_ker_decompHomS [FiniteDimensional ℚ_[p] L]
    (ι : Kb →ₐ[K] AlgebraicClosure L) {n : ℕ} (hn : n ≠ 0) (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (i : ℕ) :
    Function.Bijective fun x : continuousCohomology (i + 1) (ofDiscreteModule ℤ
      (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker (LocalUnits L)) ↦
        n • x := by
  let := finiteExtensionValuativeRel ℚ_[p] L
  let := finiteExtensionNormedFieldTopology ℚ_[p] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  let N : Subgroup (Field.absoluteGaloisGroup L) :=
    (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker
  have hN : IsClosed (N : Set (Field.absoluteGaloisGroup L)) :=
    isClosed_singleton.preimage (decompHomS ι S).continuous
  let r := absoluteGaloisGroupRestrictEquiv L
  let H : Subgroup (AbsoluteGaloisGroup L) := N.comap (r.symm : AbsoluteGaloisGroup L →* _)
  have hH : IsClosed (H : Set (AbsoluteGaloisGroup L)) := hN.preimage r.symm.continuous
  have hr (g : N) : r g.1 ∈ H := by
    change r.symm (r g.1) ∈ N
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact g.2
  let e : N ≃ₜ* H :=
    { toFun g := ⟨r g.1, hr g⟩
      invFun h := ⟨r.symm h, h.2⟩
      left_inv g := Subtype.ext (r.symm_apply_apply _)
      right_inv h := Subtype.ext (r.apply_symm_apply _)
      map_mul' a b := Subtype.ext (map_mul r _ _)
      continuous_toFun := Continuous.subtype_mk (r.continuous.comp continuous_subtype_val) hr
      continuous_invFun :=
        Continuous.subtype_mk (r.symm.continuous.comp continuous_subtype_val) fun h ↦ h.2 }
  have hμ (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) (k : ℕ) (h : H) (x : KummerCoeff L (q ^ k)) :
      h • x = x := by
    obtain ⟨g, hg⟩ := h
    obtain ⟨j, hj⟩ := exists_addEquiv_fixedPoints_ramKernel_kummerCoeff K Kb S
      (pow_ne_zero k hq.ne_zero)
      (fun q' hq' hd ↦ (Nat.prime_dvd_prime_iff_eq hq' hq).1 (hq'.dvd_of_dvd_pow hd) ▸
        hS q hq hqn) ι
    obtain ⟨c, rfl⟩ := j.surjective x
    have h := hj (r.symm g) c
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    refine h.symm.trans (congrArg j ?_)
    have hg' : decompHomS ι S (r.symm g) = 1 := hg
    rw [hg', one_smul]
  let f : UnitsCoeff L ≃ₗ[ℤ] LocalUnits L := LinearEquiv.refl ℤ (UnitsCoeff L)
  exact bijective_nsmul_of_bijective _
    (TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv e f
      (fun _ _ ↦ rfl) (i + 1)) (fun x ↦ map_nsmul _ n x)
    (bijective_nsmul_continuousCohomology_unitsCoeff L hH hn hμ i)

end Kernel

section Odd

open TauCeti.ContinuousCohomology (exists_openSubgroup_index_nsmul_eq_zero)

/-- The positive cohomology of a group of order dividing `2` is killed by `2`. -/
private theorem two_nsmul_eq_zero_of_card_dvd_two {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : Nat.card G ∣ 2) (X : TopRep.{0} ℤ G)
    [DiscreteTopology X.V] (n : ℕ) (x : continuousCohomology (n + 1) X) : 2 • x = 0 := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_index_nsmul_eq_zero n x
  obtain ⟨k, hk⟩ := ((U : Subgroup G).index_dvd_card).trans hG
  rw [hk, mul_comm, mul_smul, hU, smul_zero]

/-- Multiplication by an odd integer is the identity on the positive cohomology of a group of order
dividing `2`. -/
theorem bijective_nsmul_of_card_dvd_two {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : Nat.card G ∣ 2) (X : TopRep.{0} ℤ G)
    [DiscreteTopology X.V] {m : ℕ} (hodd : Odd m) (n : ℕ) :
    Function.Bijective fun x : continuousCohomology (n + 1) X ↦ m • x := by
  have h (x : continuousCohomology (n + 1) X) : m • x = x := by
    obtain ⟨k, rfl⟩ := hodd
    rw [add_smul, one_smul, mul_comm, mul_smul, two_nsmul_eq_zero_of_card_dvd_two hG, smul_zero,
      zero_add]
  exact (congrArg Function.Bijective (funext h)).mpr Function.bijective_id

/-- The positive cohomology of a group of order dividing `2` with coefficients killed by an odd
integer vanishes. -/
theorem subsingleton_continuousCohomology_of_odd_nsmul {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : Nat.card G ∣ 2) (X : TopRep.{0} ℤ G)
    [DiscreteTopology X.V] {m : ℕ} (hodd : Odd m) (hm : ∀ v : X.V, m • v = 0) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) X) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hmx : m • x = 0 := by
    have h0 : m • 𝟙 X = 0 := TopRep.hom_ext (DFunLike.ext _ _ fun v ↦ hm v)
    have h1 := (ContinuousCohomology.continuousCohomologyFunctor ℤ G (n + 1)).map_nsmul
      (f := 𝟙 X) (n := m)
    rw [h0, Functor.map_zero, CategoryTheory.Functor.map_id] at h1
    exact (ConcreteCategory.congr_hom h1 x).symm
  exact (bijective_nsmul_of_card_dvd_two hG X hodd n).1 (hmx.trans (smul_zero m).symm)

/-- `Extʳ_H(A, Y) = 0` for `r ≥ 1` if `H` has order dividing `2`, the finite module `A` is killed by
an odd `n` and `Y` is `n`-divisible. -/
theorem subsingleton_ext_of_card_dvd_two {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] (φ : H →ₜ* G)
    (hH : Nat.card H ∣ 2) {n : ℕ} (hodd : Odd n) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
    (hA : ∀ a : A, n • a = 0) (Y : Type) [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [DistribMulAction H Y] [ContinuousSMul H Y] (hY : ∀ y : Y, ∃ y₀, n • y₀ = y) (r : ℕ) :
    Subsingleton (Ext ((DiscreteMod.res φ).obj (DiscreteMod.of G A)) (DiscreteMod.of H Y)
      (r + 1)) := by
  let : DistribMulAction H A := DistribMulAction.compHom A (φ : H →* G)
  have : ContinuousSMul H A := ⟨(φ.continuous.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨c⟩ := nonempty_extComparison H
  obtain ⟨k⟩ := nonempty_extInternalHomComparison c A hodd.pos.ne' hA
  have : DiscreteTopology (ofDiscreteModule ℤ H (InternalHom H A Y)).V :=
    inferInstanceAs (DiscreteTopology (InternalHom H A Y))
  have := subsingleton_continuousCohomology_of_odd_nsmul hH
    (ofDiscreteModule ℤ H (InternalHom H A Y)) hodd (fun ψ : InternalHom H A Y ↦ by
      refine InternalHom.ext (AddMonoidHom.ext fun a ↦ ?_)
      change (n • ψ : InternalHom H A Y).toAddMonoidHom a = 0
      rw [InternalHom.toAddMonoidHom_nsmul, AddMonoidHom.nsmul_apply, ← _root_.map_nsmul, hA,
        _root_.map_zero]) r
  have : Subsingleton (Ext (DiscreteMod.of H A) (DiscreteMod.of H Y) (r + 1)) :=
    (k.iso (r + 1) Y hY).injective.subsingleton
  have hid : ofIsoResInv φ (A := A) (fun _ _ ↦ rfl) ≫
      ofIsoRes φ (fun _ _ ↦ rfl) = 𝟙 _ :=
    (DiscreteMod.smooth H).ι.map_injective (by ext a; rfl)
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  have he : e = (Ext.mk₀ (ofIsoResInv φ (A := A) (fun _ _ ↦ rfl))).comp
      ((Ext.mk₀ (ofIsoRes φ (fun _ _ ↦ rfl))).comp e (zero_add _)) (zero_add _) := by
    rw [Ext.mk₀_comp_mk₀_assoc, hid, Ext.mk₀_id_comp]
  rw [he, Subsingleton.elim ((Ext.mk₀ (ofIsoRes φ (fun _ _ ↦ rfl))).comp e
    (zero_add _)) 0, Ext.comp_zero]

end Odd

section Ideles

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_extIdeles {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

local instance continuousSMul_fixedPoints_extIdeles (S : Finset ℕ) (A : Type)
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction Gal(Kb/K) A] [ContinuousSMul Gal(Kb/K) A] :
    ContinuousSMul (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) A) :=
  continuousSMul_quotient_fixedPoints_addSubgroup _ _

local instance isAlgebraic_extIdeles : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

set_option hygiene false in
local notation "JS" => FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)

set_option hygiene false in
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)))

variable {K Kb}

/-- The place map `J_S → (Lˢ)ˣ` as an additive map into `LocalUnits L`. -/
noncomputable def idelePlaceUnits (S : Finset ℕ) (p : S.filter Nat.Prime) (L : Type) [Field L]
    [CharZero L] [Algebra K L] [Algebra ℚ_[p] L] (ι : Kb →ₐ[K] AlgebraicClosure L) :
    JS →+ LocalUnits L :=
  (idelePlace K Kb S p L ι).comp (AddSubgroup.subtype _)

omit [NumberField K] in
theorem idelePlaceUnits_smul (S : Finset ℕ) (p : S.filter Nat.Prime) (L : Type) [Field L]
    [CharZero L] [Algebra K L] [Algebra ℚ_[p] L] (ι : Kb →ₐ[K] AlgebraicClosure L)
    (σ : Field.absoluteGaloisGroup L) (x : JS) :
    idelePlaceUnits S p L ι (decompHomS ι (S : Set ℕ) σ • x) = σ • idelePlaceUnits S p L ι x :=
  idelePlace_decompHomS_smul K Kb S p L ι σ x

section Places

variable {S : Finset ℕ} {I : S.filter Nat.Prime → Type} [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
  [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
  [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]

/-- The completions of `K` at the places above `S ∪ {∞}`. -/
private def PlaceField : ((Σ p, I p) ⊕ MaximalSpectrum (ℝ ⊗[ℚ] K)) → Type
  | .inl j => Lw j.1 j.2
  | .inr w => ArchField K w

private noncomputable instance : ∀ j, Field (PlaceField (K := K) Lw j)
  | .inl j => inferInstanceAs (Field (Lw j.1 j.2))
  | .inr w => inferInstanceAs (Field (ArchField K w))

private instance : ∀ j, CharZero (PlaceField (K := K) Lw j)
  | .inl j => inferInstanceAs (CharZero (Lw j.1 j.2))
  | .inr w => inferInstanceAs (CharZero (ArchField K w))

private noncomputable instance : ∀ j, Algebra K (PlaceField (K := K) Lw j)
  | .inl j => inferInstanceAs (Algebra K (Lw j.1 j.2))
  | .inr w => inferInstanceAs (Algebra K (ArchField K w))

variable {Lw}

/-- The embeddings of `K̄` into the algebraic closures of the completions. -/
private noncomputable def placeEmb (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i))
    (κ : ∀ w, Kb →ₐ[K] AlgebraicClosure (ArchField K w)) :
    ∀ j, Kb →ₐ[K] AlgebraicClosure (PlaceField (K := K) Lw j)
  | .inl j => ι j.1 j.2
  | .inr w => κ w

/-- The archimedean place maps on `J_S`. -/
private noncomputable def ideleArchUnits (S : Finset ℕ) (w : MaximalSpectrum (ℝ ⊗[ℚ] K))
    (κ : Kb →ₐ[K] AlgebraicClosure (ArchField K w)) : JS →+ LocalUnits (ArchField K w) :=
  (MonoidHom.toAdditive (Units.map
    ((sepClosureEquivAlgClosure (ArchField K w)).symm.toRingEquiv.toRingHom.comp
      ((semilocalPlace K ℝ (ArchField K w) κ).toRingHom.comp
        (RingHom.snd (∀ q : S.filter Nat.Prime, Kb ⊗[ℚ] ℚ_[q]) (Kb ⊗[ℚ] ℝ)))).toMonoidHom)).comp
    (AddSubgroup.subtype _)

private theorem ideleArchUnits_smul (S : Finset ℕ) (w : MaximalSpectrum (ℝ ⊗[ℚ] K))
    (κ : Kb →ₐ[K] AlgebraicClosure (ArchField K w))
    (σ : Field.absoluteGaloisGroup (ArchField K w)) (x : JS) :
    ideleArchUnits S w κ (decompHomS κ (S : Set ℕ) σ • x) = σ • ideleArchUnits S w κ x := by
  apply Additive.toMul.injective
  apply Units.ext
  exact (congrArg (sepClosureEquivAlgClosure (ArchField K w)).symm
    (semilocalPlace_tensorGal K ℝ κ σ _)).trans
    (sepClosureEquivAlgClosure_symm_apply_smul (ArchField K w) σ _)

/-- The place maps on `J_S`, at the places above `S ∪ {∞}`. -/
private noncomputable def placeUnits (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i))
    (κ : ∀ w, Kb →ₐ[K] AlgebraicClosure (ArchField K w)) :
    ∀ j, JS →+ LocalUnits (PlaceField (K := K) Lw j)
  | .inl j => idelePlaceUnits S j.1 (Lw j.1 j.2) (ι j.1 j.2)
  | .inr w => ideleArchUnits S w (κ w)

omit [∀ p, Fintype (I p)] in
private theorem placeUnits_smul (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i))
    (κ : ∀ w, Kb →ₐ[K] AlgebraicClosure (ArchField K w)) :
    ∀ j (σ : Field.absoluteGaloisGroup (PlaceField (K := K) Lw j)) (x : JS),
      placeUnits ι κ j (decompHomS (placeEmb ι κ j) (S : Set ℕ) σ • x) = σ • placeUnits ι κ j x
  | .inl j => idelePlaceUnits_smul S j.1 (Lw j.1 j.2) (ι j.1 j.2)
  | .inr w => ideleArchUnits_smul S w (κ w)

/-- The value in `L̄` of an element of `LocalUnits L`. -/
private noncomputable def unitVal (L : Type) [Field L] [CharZero L] (u : LocalUnits L) :
    AlgebraicClosure L :=
  sepClosureEquivAlgClosure L (((show UnitsCoeff L from u).toMul : (SeparableClosure L)ˣ) :
    SeparableClosure L)

private theorem unitVal_injective (L : Type) [Field L] [CharZero L] :
    Function.Injective (unitVal L) :=
  fun _ _ h ↦ Additive.toMul.injective (Units.ext ((sepClosureEquivAlgClosure L).injective h))

private theorem unitVal_ne_zero (L : Type) [Field L] [CharZero L] (u : LocalUnits L) :
    unitVal L u ≠ 0 :=
  (map_ne_zero (sepClosureEquivAlgClosure L)).mpr (Units.ne_zero _)

private theorem unitVal_smul (L : Type) [Field L] [CharZero L] (σ : Gal(AlgebraicClosure L/L))
    (u : LocalUnits L) :
    unitVal L ((show Field.absoluteGaloisGroup L from σ) • u) = σ (unitVal L u) := by
  refine (sepClosureEquivAlgClosure L).symm.injective ?_
  refine ((sepClosureEquivAlgClosure L).symm_apply_apply _).trans ?_
  refine Eq.trans ?_ (sepClosureEquivAlgClosure_symm_apply_smul L σ _).symm
  exact congrArg (absoluteGaloisGroupRestrictEquiv L σ • ·)
    ((sepClosureEquivAlgClosure L).symm_apply_apply _).symm

/-- `J_S` is the product of the modules coinduced from the unit groups of the algebraic closures of
the completions at the places above `S ∪ {∞}`. -/
private theorem isCoinducedFamily_placeUnits
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i))
    (κ : ∀ w, Kb →ₐ[K] AlgebraicClosure (ArchField K w)) :
    DiscreteMod.IsCoinducedFamily (fun j ↦ decompHomS (placeEmb ι κ j) (S : Set ℕ))
      (placeUnits ι κ) := by
  intro c hc hcσ
  have key := existsUnique_ideles S hL ι κ
    (fun p i g ↦ unitVal (Lw p i) (c (.inl ⟨p, i⟩) g))
    (fun p i ↦ (hc (.inl ⟨p, i⟩)).comp (unitVal (Lw p i)))
    (fun p i σ g ↦ (congrArg (unitVal (Lw p i)) (hcσ (.inl ⟨p, i⟩) σ g)).trans
      (unitVal_smul (Lw p i) σ _))
    (fun p i g ↦ unitVal_ne_zero _ _)
    (fun w g ↦ unitVal (ArchField K w) (c (.inr w) g))
    (fun w ↦ (hc (.inr w)).comp (unitVal (ArchField K w)))
    (fun w σ g ↦ (congrArg (unitVal (ArchField K w)) (hcσ (.inr w) σ g)).trans
      (unitVal_smul (ArchField K w) σ _))
    (fun w g ↦ unitVal_ne_zero _ _)
  refine (existsUnique_congr fun x ↦ ?_).mp key
  have h1 (p : S.filter Nat.Prime) (i : I p) (g : GalS K Kb S) :
      unitVal (Lw p i) (show LocalUnits (Lw p i) from placeUnits ι κ (.inl ⟨p, i⟩) (g • x)) =
        semilocalPlace K ℚ_[p] (Lw p i) (ι p i) ((Additive.toMul
          (g • x : FixedPoints.addSubgroup _ _).val : (SAdeleRing Kb S)ˣ).val.1 p) :=
    (sepClosureEquivAlgClosure (Lw p i)).apply_symm_apply _
  have h2 (w) (g : GalS K Kb S) :
      unitVal (ArchField K w)
        (show LocalUnits (ArchField K w) from placeUnits ι κ (.inr w) (g • x)) =
        semilocalPlace K ℝ (ArchField K w) (κ w) (Additive.toMul
          (g • x : FixedPoints.addSubgroup _ _).val : (SAdeleRing Kb S)ˣ).val.2 :=
    (sepClosureEquivAlgClosure (ArchField K w)).apply_symm_apply _
  constructor
  · rintro ⟨h, h'⟩ (⟨p, i⟩ | w) g
    · exact unitVal_injective _ ((h1 p i g).trans (h p i g))
    · exact unitVal_injective _ ((h2 w g).trans (h' w g))
  · refine fun h ↦ ⟨fun p i g ↦ ?_, fun w g ↦ ?_⟩
    · exact (h1 p i g).symm.trans (congrArg (unitVal (Lw p i)) (h (.inl ⟨p, i⟩) g))
    · exact (h2 w g).symm.trans (congrArg (unitVal (ArchField K w)) (h (.inr w) g))

end Places

/-- **`Ext` into the `S`-idèles is local.** Let `M` be a finite discrete `G_S`-module of odd order
with prime factors in `S`, `M^D` its Cartier dual, and `L_{p,i}` the completions of `K` above the
primes of `S`. For `r ≥ 1` restriction to the local Galois groups and the place maps give an
isomorphism `Extʳ_{G_S}(M^D, J_S) ≅ ∏_{p,i} Extʳ_{G_{L_{p,i}}}(M^D, (L̄_{p,i})ˣ)`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Lemma 4.13 and its
proof, pp. 59–60. -/
theorem bijective_extRes_ideles (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (r : ℕ) (hr : 1 ≤ r) :
    Function.Bijective fun (e : Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) r) p i ↦
      DiscreteMod.extRes (decompHomS (ι p i) (S : Set ℕ)) (DiscreteMod.of (GalS K Kb S) MD)
        (idelePlaceUnits S p (Lw p i) (ι p i)) (idelePlaceUnits_smul S p (Lw p i) (ι p i)) r e := by
  classical
  have hn : Nat.card M ≠ 0 := Nat.card_pos.ne'
  have hMD (χ : MD) : Nat.card M • χ = 0 := by
    refine InternalHom.ext (AddMonoidHom.ext fun m ↦ ?_)
    rw [InternalHom.toAddMonoidHom_nsmul, InternalHom.toAddMonoidHom_zero,
      AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply, ← _root_.map_nsmul, card_nsmul_eq_zero',
      _root_.map_zero]
  let κ (w : MaximalSpectrum (ℝ ⊗[ℚ] K)) : Kb →ₐ[K] AlgebraicClosure (ArchField K w) :=
    IsAlgClosed.lift
  have hA : Nat.card M • 𝟙 (DiscreteMod.of (GalS K Kb S) MD) = 0 :=
    (DiscreteMod.smooth (GalS K Kb S)).ι.map_injective
      (Rep.hom_ext (DFunLike.ext _ _ fun χ ↦ hMD χ))
  have hker (w) (k : ℕ) : Function.Bijective fun x : continuousCohomology (k + 1)
      (ofDiscreteModule ℤ (decompHomS (κ w) (S : Set ℕ) :
        Field.absoluteGaloisGroup (ArchField K w) →* GalS K Kb S).ker
          (LocalUnits (ArchField K w))) ↦ Nat.card M • x := by
    have : CompactSpace (decompHomS (κ w) (S : Set ℕ) :
        Field.absoluteGaloisGroup (ArchField K w) →* GalS K Kb S).ker :=
      isCompact_iff_compactSpace.mp (isClosed_singleton.preimage
        (decompHomS (κ w) (S : Set ℕ)).continuous).isCompact
    have : DiscreteTopology (ofDiscreteModule ℤ (decompHomS (κ w) (S : Set ℕ) :
        Field.absoluteGaloisGroup (ArchField K w) →* GalS K Kb S).ker
          (LocalUnits (ArchField K w))).V :=
      inferInstanceAs (DiscreteTopology (LocalUnits (ArchField K w)))
    exact bijective_nsmul_of_card_dvd_two ((Subgroup.card_subgroup_dvd_card _).trans
      (natCard_absoluteGaloisGroup_archField_dvd K w)) _ hodd k
  have hbij := DiscreteMod.bijective_extRes_of_coinduced
    (fun j ↦ decompHomS (placeEmb ι κ j) (S : Set ℕ)) (DiscreteMod.of (GalS K Kb S) MD) hA r JS
    (fun j ↦ LocalUnits (PlaceField (K := K) Lw j)) (placeUnits ι κ) (placeUnits_smul ι κ)
    (isCoinducedFamily_placeUnits hL ι κ) (by
      rintro (⟨p, i⟩ | w) k
      · exact bijective_nsmul_continuousCohomology_ker_decompHomS (p := p) (L := Lw p i) (ι p i) hn
          hS k
      · exact hker w k)
  have harch (w) : Subsingleton (Ext ((DiscreteMod.res (decompHomS (κ w) (S : Set ℕ))).obj
      (DiscreteMod.of (GalS K Kb S) MD)) (DiscreteMod.of (Field.absoluteGaloisGroup (ArchField K w))
        (LocalUnits (ArchField K w))) r) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact subsingleton_ext_of_card_dvd_two _ (natCard_absoluteGaloisGroup_archField_dvd K w) hodd MD
      hMD _ (exists_nsmul_eq_localUnits _ hn) k
  refine ⟨fun x y hxy ↦ hbij.injective (funext fun j ↦ ?_), fun z ↦ ?_⟩
  · rcases j with ⟨p, i⟩ | w
    · exact congrFun (congrFun hxy p) i
    · exact (harch w).elim _ _
  · obtain ⟨y, hy⟩ := hbij.surjective (Sum.rec (fun j ↦ z j.1 j.2) fun w ↦ 0)
    exact ⟨y, funext fun p ↦ funext fun i ↦ congrFun hy (.inl ⟨p, i⟩)⟩

end Ideles

end SectionConjecture.Standard
