import SectionConjecture.Standard.IdeleClassFormation
import SectionConjecture.Standard.PoitouTateLocal
import SectionConjecture.Standard.GlobalGaloisCohomology
import SectionConjecture.Standard.GlobalEulerProduct

/-!
# Poitou–Tate duality for `G_{K,S}` from the idèle class formation

Let `K` be a number field, `S` a finite set of rational primes and `M` a finite discrete
`G_{K,S}`-module of odd order divisible only by primes in `S`. This file proves one half of the
exactness of the Poitou–Tate sequence at `P¹ = ∏_{v ∈ S} H¹(K_v, M)`
(`exists_poitouTate_exact_one`): a family of local classes orthogonal to the localizations of
`H¹(G_{K,S}, M^D)` is the localization of a global class. The proof is the diagram chase of
Milne, *Arithmetic Duality Theorems*, I, proof of Theorem 4.10, in the `Ext_{G_S}(M^D, -)`
sequence of `0 → E_S → J_S → C_S → 0`, using the class formation `(G_S, C_S)`
(`Standard/IdeleClassFormation.lean`, `Standard/ClassFormation.lean`) and the order of
`H²(K_v, μ_{#M})` (`Standard/PoitouTateLocal.lean`).

It also proves, by the same `Ext` sequence, that `H²(G_{K,S}, M)` is finite
(`finite_continuousCohomology_two_galS`), and states that `Hⁿ(G_{K,S}, M) = 0` for `n ≥ 3`
(`subsingleton_continuousCohomology_galS_of_three_le`, an open goal, with the planned proof in its
docstring). From these and Hermite's theorem, `Hⁿ(G_{K,S}, M)` is finite for all `n`
(`finite_continuousCohomology_galS`), and vanishes for `n ≥ 3` and odd-order coefficients
(`subsingleton_continuousCohomology_galS`).

* `exists_completionSystem`: a full system of completions of `K` over the primes of `S`.
* `exists_injective_torsionBy_addCircle`: `(1/n)ℤ/ℤ` embeds into `K̄ˣ`.
* `nsmul_card_cartierDual_eq_zero`: `#M` kills `M^D`.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian Limits PartI TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.ContinuousCohomology
open scoped TensorProduct

section Torsion

/-- A homomorphism `ℤ/n → A` sending `1` to an element of order `n` is injective. -/
theorem injective_zmod_lift_of_addOrderOf {A : Type*} [AddCommGroup A] {n : ℕ} (a : A)
    (ha : addOrderOf a = n) :
    Function.Injective (ZMod.lift n ⟨zmultiplesHom A a, by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ha, addOrderOf_nsmul_eq_zero]⟩) := by
  refine (injective_iff_map_eq_zero _).mpr fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
  rw [ZMod.lift_coe, zmultiplesHom_apply] at hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← ha]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk

/-- For `n > 0`, the `n`-torsion of `ℚ/ℤ` is cyclic of order `n`. -/
theorem nonempty_zmod_addEquiv_torsionBy_addCircle {n : ℕ} (hn : 0 < n) :
    Nonempty (ZMod n ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have ha : addOrderOf ((1 / n : ℚ) : AddCircle (1 : ℚ)) = n := AddCircle.addOrderOf_period_div hn
  have hf := injective_zmod_lift_of_addOrderOf _ ha
  set f := ZMod.lift n ⟨zmultiplesHom _ ((1 / n : ℚ) : AddCircle (1 : ℚ)), _⟩
  have hfT : ∀ k, f k ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) := fun k ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      _root_.map_zero]
  have hsurj : ∀ u ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ), ∃ k, f k = u := by
    intro u hu
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [AddSubgroup.torsionBy.nsmul_iff, ← QuotientAddGroup.mk_nsmul] at hu
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mp hu
    refine ⟨m, ?_⟩
    rw [ZMod.lift_coe, zmultiplesHom_apply, ← QuotientAddGroup.mk_zsmul]
    congr 1
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
    rw [zsmul_eq_mul, hm]
    field_simp
  exact ⟨AddEquiv.ofBijective (f.codRestrict _ hfT) ⟨fun x y h ↦ hf (congrArg Subtype.val h),
    fun u ↦ (hsurj u u.2).imp fun k hk ↦ Subtype.ext hk⟩⟩

/-- For `n > 0`, the `n`-torsion of `ℚ/ℤ` embeds into `K̄ˣ`, for an algebraically closed field `K̄`
of characteristic zero. -/
theorem exists_injective_torsionBy_addCircle (Kb : Type) [Field Kb] [IsAlgClosed Kb] [CharZero Kb]
    {n : ℕ} (hn : 0 < n) :
    ∃ θ : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) →+ Additive Kbˣ,
      Function.Injective θ := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : Kb) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Kb n
  obtain ⟨e⟩ := nonempty_zmod_addEquiv_torsionBy_addCircle hn
  set b : Additive Kbˣ := Additive.ofMul (hζ.isUnit hn.ne').unit
  have hb : addOrderOf b = n := by
    rw [addOrderOf_ofMul_eq_orderOf, ← ((IsPrimitiveRoot.coe_units_iff).mp
      (by simpa using hζ)).eq_orderOf]
  exact ⟨(ZMod.lift n ⟨zmultiplesHom _ b, by
      rw [zmultiplesHom_apply, natCast_zsmul, ← hb, addOrderOf_nsmul_eq_zero]⟩).comp
      e.symm.toAddMonoidHom, (injective_zmod_lift_of_addOrderOf b hb).comp e.symm.injective⟩

/-- The image of `x` under a homomorphism is killed by the cardinality of the source. -/
theorem card_nsmul_map_eq_zero {A B : Type*} [AddGroup A] [AddMonoid B] (f : A →+ B) (x : A) :
    Nat.card A • f x = 0 := by
  rw [← map_nsmul, card_nsmul_eq_zero', _root_.map_zero]

/-- `Hom(F, ℚ/ℤ)` is finite for a finite group `F`. -/
theorem finite_addMonoidHom_addCircle (F : Type*) [AddCommGroup F] [Finite F] :
    Finite (F →+ AddCircle (1 : ℚ)) := by
  have hn : 0 < Nat.card F := Nat.card_pos
  obtain ⟨e⟩ := nonempty_zmod_addEquiv_torsionBy_addCircle hn
  have : NeZero (Nat.card F) := ⟨hn.ne'⟩
  have : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (Nat.card F : ℤ)) :=
    Finite.of_equiv _ e.toEquiv
  exact Finite.of_injective (fun (φ : F →+ AddCircle (1 : ℚ)) x ↦
    (⟨φ x, AddSubgroup.torsionBy.nsmul_iff.mpr (card_nsmul_map_eq_zero φ x)⟩ :
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (Nat.card F : ℤ)))
    fun φ ψ h ↦ AddMonoidHom.ext fun x ↦ congrArg Subtype.val (congrFun h x)

/-- A group is finite if a homomorphism from it has finite target and its kernel lies in the
image of a finite group. -/
theorem finite_of_ker_le_range {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddGroup C]
    (g : C →+ A) (f : A →+ B) (h : ∀ a, f a = 0 → ∃ c, g c = a) (hB : Finite B)
    (hC : Finite C) : Finite A := by
  have hK : (f.ker : Set A).Finite :=
    (Set.finite_range g).subset fun a ha ↦ h a (AddMonoidHom.mem_ker.mp ha)
  have : Finite f.ker := hK.to_subtype
  have : Finite (A ⧸ f.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).toEquiv.symm
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.ker)).symm

end Torsion

section ExtNsmul

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

/-- `k • β` composed on the right. -/
theorem Ext.comp_nsmul' {X Y Z : C} {a b c : ℕ} (α : Ext X Y a) (β : Ext Y Z b) (h : a + b = c)
    (k : ℕ) : α.comp (k • β) h = k • α.comp β h := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.comp_add, ih, succ_nsmul]

/-- `k • α` composed on the left. -/
theorem Ext.nsmul_comp' {X Y Z : C} {a b c : ℕ} (α : Ext X Y a) (β : Ext Y Z b) (h : a + b = c)
    (k : ℕ) : (k • α).comp β h = k • α.comp β h := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.add_comp, ih, succ_nsmul]

/-- `Ext.mk₀` commutes with `k • -`. -/
theorem Ext.mk₀_nsmul' {X Y : C} (f : X ⟶ Y) (k : ℕ) : Ext.mk₀ (k • f) = k • Ext.mk₀ f := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.mk₀_add, ih, succ_nsmul]

end ExtNsmul

section Chase

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_global {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

local instance (S : Finset ℕ) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction Gal(Kb/K) A] [ContinuousSMul Gal(Kb/K) A] :
    ContinuousSMul (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) A) :=
  continuousSMul_quotient_fixedPoints_addSubgroup _ _

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

set_option hygiene false in
/-- The `S`-idèles `J_S`, as a type (`idelesS` is `DiscreteMod.of` of it). -/
local notation "JS" => FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)

set_option hygiene false in
/-- `Hⁿ(G_{K,S}, X)`. -/
local notation "HG[" n ", " X "]" =>
  continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) X)

set_option hygiene false in
/-- The Cartier dual `Hom(M, μ_{#M}(K_S))` of `M`. -/
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)))

set_option hygiene false in
/-- `Hⁿ(K_v, M)` at the place of `K` given by `ι p i`. -/
local notation "HL[" n ", " p ", " i "]" =>
  continuousCohomology n (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S) M))

set_option hygiene false in
/-- The localization `Hⁿ(G_{K,S}, X) → Hⁿ(K_v, X)` at the place given by `ι p i` (`locS`). -/
local notation "LOC[" n ", " X ", " p ", " i "]" =>
  (locS (ι p i) (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) X) n).hom

set_option hygiene false in
/-- The evaluation pairing `M × M^D → μ_{#M}` over the completion given by `ι p i`. -/
local notation "PL[" p ", " i "]" =>
  (cartierPairing K Kb (S : Set ℕ) M).res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)


set_option hygiene false in
/-- `H²(K_v, μ_{#M})` at the place given by `ι p i`. -/
local notation "HMu[" p ", " i "]" =>
  continuousCohomology 2 (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S)
      (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))))

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
/-- The Cartier dual `M^D = Hom(M, μ_{#M})` is killed by `#M`. -/
theorem nsmul_card_cartierDual_eq_zero (S : Finset ℕ) (M : Type) [AddCommGroup M]
    [DistribMulAction (GalS K Kb S) M] (φ : MD) : Nat.card M • φ = 0 := by
  refine InternalHom.ext (AddMonoidHom.ext fun m ↦ ?_)
  rw [InternalHom.toAddMonoidHom_nsmul, InternalHom.toAddMonoidHom_zero, AddMonoidHom.nsmul_apply,
    AddMonoidHom.zero_apply, ← _root_.map_nsmul, card_nsmul_eq_zero', _root_.map_zero]

omit [NumberField K] [CharZero Kb] in
/-- `#M` kills the identity of `M^D`, as a discrete `G_{K,S}`-module. -/
theorem nsmul_card_id_cartierDual (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M] :
    Nat.card M • 𝟙 (DiscreteMod.of (GalS K Kb S) MD) = 0 := by
  refine (ObjectProperty.ι _).map_injective ?_
  rw [Functor.map_nsmul, Functor.map_zero, CategoryTheory.Functor.map_id]
  ext x
  exact nsmul_card_cartierDual_eq_zero K Kb S M x

omit [NumberField K] [CharZero Kb] in
/-- `#M` kills `Extⁿ(Y, M^D)`. -/
theorem nsmul_card_ext_cartierDual (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    {Y : DiscreteMod (GalS K Kb S)} {n : ℕ} (z : Ext Y (DiscreteMod.of (GalS K Kb S) MD) n) :
    Nat.card M • z = 0 := by
  rw [← Ext.comp_mk₀_id z, ← Ext.comp_nsmul', ← Ext.mk₀_nsmul', nsmul_card_id_cartierDual,
    Ext.mk₀_zero, Ext.comp_zero]

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
/-- The primes dividing `#M^D` divide `#M`, so they lie in `S` if those of `#M` do. -/
theorem mem_of_prime_dvd_card_cartierDual (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card MD → p ∈ S := fun p hp hpd ↦ by
  have : Fact p.Prime := ⟨hp⟩
  have h := exists_prime_addOrderOf_dvd_card' p hpd
  exact hS p hp (h.choose_spec ▸ addOrderOf_dvd_of_nsmul_eq_zero
    (nsmul_card_cartierDual_eq_zero K Kb S M h.choose))

omit [CharZero Kb] in
/-- A full system of completions of `K` over the primes of `S`: for each prime `p ∈ S`, fields
`L_{p,i}` finite over `ℚ_p` with `ℚ_p ⊗_ℚ K → ∏ᵢ L_{p,i}` bijective (there is at least one), and
embeddings `K̄ → L̄_{p,i}` over `K`. -/
theorem exists_completionSystem (S : Finset ℕ) :
    ∃ (I : S.filter Nat.Prime → Type) (_ : ∀ p, Fintype (I p)) (Lw : ∀ p, I p → Type)
      (_ : ∀ p i, Field (Lw p i)) (_ : ∀ p i, CharZero (Lw p i)) (_ : ∀ p i, Algebra K (Lw p i))
      (_ : ∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i))
      (_ : ∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)),
      (∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
        Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
          (algebraMap K (Lw p i)).toRatAlgHom)) ∧
      (∀ p, Nonempty (I p)) ∧ Nonempty (∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) := by
  choose I hI Lw hF hC hK hQ hfd hbij using
    fun p : S.filter Nat.Prime ↦ exists_bijective_padicCompletionsMap (p : ℕ) K
  refine ⟨I, hI, Lw, hF, hC, hK, hQ, hfd, hbij, fun p ↦ ?_, ⟨fun p i ↦ IsAlgClosed.lift⟩⟩
  by_contra h
  have : IsEmpty (I p) := not_nonempty_iff.mp h
  have := sum_finrank_eq_finrank_of_bijective (hbij p)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact Module.finrank_pos.ne this

set_option maxHeartbeats 400000 in
/-- **Standard result.** Exactness of the Poitou–Tate sequence at `P¹`, in one direction, for a
module of odd order. Let `K` be a number field, `S` a finite set of rational primes, `M` a finite
discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, and `M^D = Hom(M, μ)` its
Cartier dual. For each prime `p ∈ S` let the `L_{p,i}` be the completions of `K` at the places
over `p` (the map `ℚ_p ⊗_ℚ K → ∏ᵢ L_{p,i}` bijective), with `ι p i : K̄ → L̄_{p,i}` over `K`.
Let `y = (y_v)_v` be a family of classes `y_v ∈ H¹(K_v, M)`, over the places `v` above `S`. If
`Σ_v inv_v(y_v ⌣ loc_v z) = 0` for every `z ∈ H¹(G_{K,S}, M^D)`, then `y` is the localization
of a class of `H¹(G_{K,S}, M)`. Here `loc_v` is restriction along the decomposition map
`decompHomS (ι p i)` (`locS`), and `⌣ : H¹(K_v, M) × H¹(K_v, M^D) → H²(K_v, μ)` is the cup
product of the evaluation pairing `M × M^D → μ` (`cartierPairing`). In the Poitou–Tate sequence
`H¹(G_S, M) → P¹ → H¹(G_S, M^D)^*` this is the inclusion of the kernel of the second map in the
image of the first; the other inclusion is global reciprocity, and is not stated. The archimedean
places contribute nothing, as `M` has odd order.

How `inv_v` is specified. It is replaced by an injective homomorphism
`j p i : H²(L_{p,i}, μ_{#M}) → K̄ˣ`; `j = θ ∘ inv_v` for one embedding `θ : (1/#M)ℤ/ℤ → K̄ˣ` is a
choice, and sign conventions for the cup product are absorbed into `j`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I: Theorem 4.10
and the exact sequence stated after it, p. 57, with `P^r_S(K, M)` as defined before Lemma 4.8,
p. 55, and the map `P¹ → H¹(G_S, M^D)^*` dual to the localization under local duality
(Corollary 2.3). Also J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Springer, 2008, (8.6.10).

Proof. The `Ext_{G_S}(M^D, -)` sequence of `0 → E_S → J_S → C_S → 0` contains
`Ext¹(M^D, E_S) → Ext¹(M^D, J_S) → Ext¹(M^D, C_S)`. By `exists_ext_dual_ideles_equiv` the first
group is `H¹(G_S, M)`, the second maps bijectively to `P¹ = ∏_v H¹(K_v, M)`, and the composite
is the localization. Let `w ∈ Ext¹(M^D, J_S)` map to `y`. Its image in `Ext¹(M^D, C_S)` is zero
if its Yoneda products with all of `Ext¹(ℤ, M^D)` vanish in `Ext²(ℤ, C_S)`, as `α¹` is injective
(`DiscreteMod.bijective_alphaMap_one` with `bijective_alphaMap_one_ideleClassesS`). The
invariant of such a product is the sum of the local invariants of its localizations
(`exists_isPClassFormation_ideleClassesS`; `#M` kills it, so it has odd order), and these are
the local cup products `y_v ⌣ loc_v z` (`exists_ext_dual_ideles_equiv`), whose sum vanishes by
hypothesis. Hence `w` comes from `Ext¹(M^D, E_S) = H¹(G_S, M)`. The embeddings `j` are
`θ ∘ inv_v ∘ kummerPlace` for an embedding `θ : (1/#M)ℤ/ℤ → K̄ˣ`
(`exists_injective_torsionBy_addCircle`); `H²(L_v, μ_{#M})` has order `#M`
(`bijective_cup_two_zero_and_card_h2_rootsOfUnity`), so `inv_v ∘ kummerPlace` lands in the
`#M`-torsion of `ℚ/ℤ`.

Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: no dependency has Poitou–Tate
duality; the project's local invariant `inv` (`Standard/LocalInvariant.lean`) is for
nonarchimedean local fields with their topology, not for the `L_{p,i}` here. -/
theorem exists_poitouTate_exact_one (S : Finset ℕ)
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
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) :
    ∃ j : ∀ p i, HMu[p, i] →+ Additive Kbˣ, (∀ p i, Function.Injective (j p i)) ∧
      ∀ y : ∀ p i, HL[1, p, i],
        (∀ z : HG[1, MD], ∑ p, ∑ i, j p i (PL[p, i].cup 1 1 (y p i) (LOC[1, MD, p, i] z)) = 0) →
        ∃ x : HG[1, M], ∀ p i, LOC[1, M, p, i] x = y p i := by
  classical
  have hn : 0 < Nat.card M := Nat.card_pos
  obtain ⟨c⟩ := nonempty_extComparison (GalS K Kb S)
  obtain ⟨inv, hinv, invL, hinvL, hB⟩ :=
    exists_isPClassFormation_ideleClassesS K Kb S I Lw hL ι c
  choose η ε hC' using exists_ext_dual_ideles_equiv K Kb S M hS hodd I Lw hL ι c
  have hε := hC'.1
  have hloc := hC'.2.2.2.1
  have hcup := hC'.2.2.2.2.1
  have hκ := hC'.2.2.2.2.2.2
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have hθ' := exists_injective_torsionBy_addCircle Kb hn
  let θ := hθ'.choose
  have hθ : Function.Injective θ := hθ'.choose_spec
  -- the local invariants of `H²(L_{p,i}, μ_{#M})`
  let lam : ∀ p i, HMu[p, i] →+ AddCircle (1 : ℚ) := fun p i ↦
    (invL p i).comp (kummerPlace K Kb S (Lw p i) (Nat.card M) (ι p i))
  have hlam : ∀ p i, Function.Injective (lam p i) := fun p i ↦ (hinvL p i).comp (hκ p i)
  have htors : ∀ p i (x : HMu[p, i]),
      lam p i x ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (Nat.card M : ℤ) := by
    intro p i x
    have hcard := (bijective_cup_two_zero_and_card_h2_rootsOfUnity K Kb S M hS p (Lw p i)
      (ι p i)).2.1
    have hx := card_nsmul_map_eq_zero (lam p i) x
    rw [hcard] at hx
    exact AddSubgroup.torsionBy.nsmul_iff.mpr hx
  refine ⟨fun p i ↦ θ.comp ((lam p i).codRestrict _ (htors p i)),
    fun p i ↦ hθ.comp fun a b h ↦ hlam p i (congrArg Subtype.val h), fun y hy ↦ ?_⟩
  let w := (hε.2 y).choose
  have hw : ε 1 w = y := (hε.2 y).choose_spec
  have hdvd := mem_of_prime_dvd_card_cartierDual K Kb S M hS
  have hinj := (DiscreteMod.bijective_alphaMap_one (ideleClassesS K Kb S) inv MD
    (fun p hp hpd ↦ hinv p (hdvd p hp hpd) hp)
    (fun p hp hpd U hU m ↦ bijective_alphaMap_one_ideleClassesS K Kb S inv hinv p
      (hdvd p hp hpd) hp U hU m)).1
  have hπ : w.comp (Ext.mk₀ (cokernel.π (unitsToIdelesS K Kb S))) (add_zero 1) = 0 := by
    refine hinj ((AddMonoidHom.ext fun (z : Ext (DiscreteMod.trivialZ (GalS K Kb S))
      (DiscreteMod.of (GalS K Kb S) MD) 1) ↦ ?_).trans (_root_.map_zero _).symm)
    change DiscreteMod.invTop inv (z.comp (w.comp (Ext.mk₀ (cokernel.π (unitsToIdelesS K Kb S)))
      (add_zero 1)) rfl) = 0
    rw [← Ext.comp_assoc z w _ rfl (add_zero 1) rfl, hB (z.comp w rfl) ⟨Nat.card M, hodd, by
      rw [← Ext.nsmul_comp', nsmul_card_ext_cartierDual, Ext.zero_comp]⟩]
    simp_rw [hcup z w, hw]
    have h := hy (c.iso 1 MD z)
    simp only [AddMonoidHom.comp_apply, ← map_sum] at h
    have h' := congrArg Subtype.val (hθ (h.trans (_root_.map_zero θ).symm))
    simpa [lam] using h'
  have hex := Ext.covariant_sequence_exact₂ _ (shortExact_ideleClassesS K Kb S) w hπ
  let u := hex.choose
  have hu : u.comp (Ext.mk₀ (unitsToIdelesS K Kb S)) (add_zero 1) = w := hex.choose_spec
  exact ⟨η 1 u, fun p i ↦ (hloc 1 u p i).symm.trans ((congrArg (fun t ↦ ε 1 t p i) hu).trans
    (congrFun (congrFun hw p) i))⟩

set_option maxHeartbeats 400000 in
/-- **Standard result.** Let `K` be a number field, `S` a finite set of rational primes and `M` a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`. Then
`H²(G_{K,S}, M)` is finite. (For `H⁰` and `H¹` this is proved:
`finite_continuousCohomology_zero_of_finite` and `finite_continuousCohomology_one_galS` in
`Standard/GlobalGaloisCohomology.lean`.)

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I,
Corollary 4.15, p. 62. That corollary needs only that `#M` is a unit away from `S`; the order of
`M` is assumed odd because the planned proof, below, uses the places above `S` only.

Proof. The `Ext_{G_S}(M^D, -)` sequence contains
`Ext¹(M^D, C_S) → Ext²(M^D, E_S) → Ext²(M^D, J_S)`, that is, `H¹(G_S, M^D)^* → H²(G_S, M) → P²`.
The first group embeds into `Hom(H¹(G_S, M^D), ℚ/ℤ)` by Tate–Nakayama for the class formation
`(G_S, C_S)` (`DiscreteMod.bijective_alphaMap_one`), and `H¹(G_S, M^D)` is finite (Hermite,
`finite_continuousCohomology_one_galS`). `P²` is finite by local duality
(`bijective_cup_two_zero_and_card_h2_rootsOfUnity`), and `Ext²(M^D, J_S) = P²` by
`exists_ext_dual_ideles_equiv`.
Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: no dependency has Poitou–Tate
duality for `G_S` or the finiteness of `H²(G_S, M)`. -/
theorem finite_continuousCohomology_two_galS (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) :
    Finite HG[2, M] := by
  obtain ⟨I, _, Lw, _, _, _, _, _, hL, -, ⟨ι⟩⟩ := exists_completionSystem K Kb S
  obtain ⟨c⟩ := nonempty_extComparison (GalS K Kb S)
  obtain ⟨inv, hinv, -, -, -⟩ := exists_isPClassFormation_ideleClassesS K Kb S I Lw hL ι c
  choose η ε hC' using exists_ext_dual_ideles_equiv K Kb S M hS hodd I Lw hL ι c
  have hdvd := mem_of_prime_dvd_card_cartierDual K Kb S M hS
  -- `Ext²(M^D, J_S) = ∏_v H²(K_v, M)` is finite, by local duality
  have hfinL : ∀ p i, Finite HL[2, p, i] := fun p i ↦ by
    obtain ⟨hbij, hcard, -⟩ :=
      bijective_cup_two_zero_and_card_h2_rootsOfUnity K Kb S M hS p (Lw p i) (ι p i)
    have : Finite HMu[p, i] := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
    have : Finite (continuousCohomology 0 (TopRep.res
        (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
        (ofDiscreteModule ℤ (GalS K Kb S) MD))) :=
      @finite_continuousCohomology_zero_of_finite _ _ _ _ _ (inferInstanceAs (Finite MD))
    exact @Finite.of_injective _ _ (DFunLike.finite _) _ hbij.1
  have hJ : Finite (Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) 2) :=
    Finite.of_injective _ hC'.2.1.1
  -- `Ext¹(M^D, C_S)` embeds into `Hom(H¹(G_S, M^D), ℚ/ℤ)`, which is finite (Hermite)
  have hCS : Finite (Ext (DiscreteMod.of (GalS K Kb S) MD) (ideleClassesS K Kb S) 1) := by
    have : Finite HG[1, MD] := finite_continuousCohomology_one_galS K Kb S _
      ⟨inferInstanceAs (Finite MD), inferInstanceAs (DiscreteTopology MD),
        (continuous_smul : Continuous fun x : GalS K Kb S × MD ↦ x.1 • x.2)⟩
    have : Finite (Ext (DiscreteMod.trivialZ (GalS K Kb S)) (DiscreteMod.of (GalS K Kb S) MD)
        (2 - 1)) := Finite.of_equiv _ (c.iso 1 MD).toEquiv.symm
    have := finite_addMonoidHom_addCircle (Ext (DiscreteMod.trivialZ (GalS K Kb S))
      (DiscreteMod.of (GalS K Kb S) MD) (2 - 1))
    exact Finite.of_injective _ (DiscreteMod.bijective_alphaMap_one (ideleClassesS K Kb S) inv MD
      (fun p hp hpd ↦ hinv p (hdvd p hp hpd) hp)
      (fun p hp hpd U hU m ↦ bijective_alphaMap_one_ideleClassesS K Kb S inv hinv p
        (hdvd p hp hpd) hp U hU m)).1
  -- `Ext¹(M^D, C_S) → Ext²(M^D, E_S) → Ext²(M^D, J_S)` is exact
  have hE : Finite (Ext (DiscreteMod.of (GalS K Kb S) MD) (unitsS K Kb S) 2) :=
    finite_of_ker_le_range
      ((shortExact_ideleClassesS K Kb S).extClass.postcomp (DiscreteMod.of (GalS K Kb S) MD)
        (show 1 + 1 = 2 from rfl))
      ((Ext.mk₀ (ideleShortComplexS K Kb S).f).postcomp (DiscreteMod.of (GalS K Kb S) MD)
        (add_zero 2))
      (fun a ha ↦ Ext.covariant_sequence_exact₁ _ (shortExact_ideleClassesS K Kb S) a ha rfl)
      hJ hCS
  exact Finite.of_equiv _ (η 2).toEquiv

/-- **Standard result.** Let `K` be a number field, `S` a finite set of rational primes and `M` a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`. Then
`Hⁿ(G_{K,S}, M) = 0` for `n ≥ 3`: `cd_p G_{K,S} ≤ 2` for the odd primes `p ∈ S`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I,
Theorem 4.10 (c), p. 57: for `n ≥ 3`, restriction maps `Hⁿ(G_S, M)` bijectively onto the product
of the `Hⁿ(K_v, M)` over the real places `v`. Each of these is the cohomology of a group of
order two in positive degree, so it is killed by `2` and by the odd order of `M`.

Planned proof (from pieces A, B, C and D(0,2), whose statements are in
`Standard/ClassFormation.lean`, `Standard/IdeleClassFormation.lean` and
`Standard/PoitouTateLocal.lean`): in the `Ext_{G_S}(M^D, -)` sequence, `Ext³(M^D, E_S) = H³(G_S, M)`
lies between `Ext²(M^D, J_S) → Ext²(M^D, C_S)`, that is, `P² → H⁰(G_S, M^D)^*`, and `Ext³(M^D, J_S)
= P³ = 0`. That map is onto: by Tate–Nakayama
(`DiscreteMod.bijective_alphaMap_two_and_subsingleton_ext`) a class of `Ext²(M^D, C_S)` is given by
a functional on `H⁰(G_S, M^D)`; it extends, `ℚ/ℤ` being divisible, along the injective restriction
to one place `v₀` over a prime dividing `#M`, and the extension is a cup product with a class of
`H²(K_{v₀}, M)` by local duality; by the sum formula for the invariants and the cup product formula
(`exists_isPClassFormation_ideleClassesS`, `exists_ext_dual_ideles_equiv`) that class, put at `v₀`
and zero elsewhere, maps to the given one. For `n ≥ 4`, `Hⁿ(G_S, M)` lies between `Ext^{n-1}(M^D,
C_S) = 0` and `P^n = 0`. Searched as for `finite_continuousCohomology_two_galS`; TauCeti's
cohomological dimension results are for pro-`p` groups, not for `G_S`. -/
theorem subsingleton_continuousCohomology_galS_of_three_le (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M)) (n : ℕ)
    (hn : 3 ≤ n) :
    Subsingleton HG[n, M] := by
  sorry

end Chase

section AllDegrees

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

open TauCeti TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

/-- **Standard result.** Let `K` be a number field and `S` a finite set of rational primes. If
`M` is a finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` is finite for every `n`. J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., BookSurge, 2006, Chapter I, Corollary 4.15 (p. 62), for the set of places of `K` above
`S` and the archimedean places. Degree `0` is `finite_continuousCohomology_zero_of_finite`,
degree `1` is `finite_continuousCohomology_one_galS` (Hermite), degree `2` is
`finite_continuousCohomology_two_galS`, and the higher degrees vanish
(`subsingleton_continuousCohomology_galS_of_three_le`). -/
theorem finite_continuousCohomology_galS (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (GalS K Kb S) M.V := ⟨hM.continuous_action⟩
  match n with
  | 0 =>
    have : Finite M := hM.finite
    exact finite_continuousCohomology_zero_of_finite M
  | 1 => exact finite_continuousCohomology_one_galS K Kb S M hM
  | 2 =>
    have := finite_continuousCohomology_two_galS K Kb S M.V hS hodd
    exact Finite.of_surjective _ (ofDiscreteModuleRestrictScalarsIntEquiv M 2).surjective
  | n + 3 =>
    have := subsingleton_continuousCohomology_galS_of_three_le K Kb S M.V hS hodd (n + 3)
      (Nat.le_add_left 3 n)
    have : Subsingleton (continuousCohomology (n + 3) M) :=
      (ofDiscreteModuleRestrictScalarsIntEquiv M (n + 3)).symm.injective.subsingleton
    exact Finite.of_subsingleton

/-- **Standard result.** Let `K` be a number field and `S` a set of rational primes. If `M` is a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` vanishes for `n ≥ 3`. So `cd_p G_{K,S} ≤ 2` for odd `p ∈ S`. J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 4.10 (c) (p. 57):
for `n ≥ 3`, restriction is a bijection from `H^n(G_{K,S}, M)` onto the product of the groups
`H^n(K_v, M)` over the real places `v`. Each of these is the cohomology of a group of order `2`
in positive degree, so it is killed by `2` and by the odd order of `M`. For finite `S` this is
`subsingleton_continuousCohomology_galS_of_three_le`. In general, every class comes from a finite
quotient of `G_{K,S}` (`exists_openNormalSubgroup_eq_zero_of_factor_through`), which factors
through `G_{K,T}` for a finite `T ⊆ S` containing the prime factors of `#M`
(`exists_galS_factor`). -/
theorem subsingleton_continuousCohomology_galS (S : Set ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (GalS K Kb S) M.V := ⟨hM.continuous_action⟩
  suffices Subsingleton (continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) M.V)) from
    (ofDiscreteModuleRestrictScalarsIntEquiv M n).symm.injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_eq_zero_of_factor_through n x
  have hs : ((Nat.card M).primeFactors : Set ℕ) ⊆ S := by
    intro q hq
    exact hS q (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
  obtain ⟨T, _, hT, φ, ψ, hφ⟩ := exists_galS_factor S _ hs U
  refine hU (GalS K Kb T) φ ψ hφ ?_
  intro A _ _ _ _ _ _ hd
  have hA (q : ℕ) (hq : q.Prime) (hdq : q ∣ Nat.card A) : q ∈ T :=
    hT (Nat.mem_primeFactors.mpr ⟨hq, hdq.trans hd, Nat.card_pos.ne'⟩)
  exact subsingleton_continuousCohomology_galS_of_three_le K Kb T A hA (hodd.of_dvd_nat hd) n hn

end AllDegrees

end SectionConjecture.Standard
