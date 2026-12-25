/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Brauer.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified
import TauCeti.NumberTheory.LocalField.InertiaDegree

/-! # Base change of unramified Brauer classes

Ported from TauCeti at commit `60d20a3f9e61779462285003ca03dae654693043`.
The source paths are given before each group of declarations.
-/

noncomputable section

open CategoryTheory Limits Rep

universe u

open ValuativeRel

namespace Nat

/-! Source: `TauCeti/Data/Nat/Carry.lean`. -/

/-- For `i, j < N` and `d N = m n`, the carry after scaling by `d` modulo `n`, together with
the quotients of the scaled summands, equals the scaled carry modulo `N` plus the quotient
of the scaled remainder. -/
theorem mul_div_add_mul_div_add_carry {n N d m i j : ℕ} (hn : 0 < n) (hd : d * N = m * n)
    (hi : i < N) (hj : j < N) :
    d * i / n + d * j / n + (if n ≤ d * i % n + d * j % n then 1 else 0) =
      d * ((i + j) % N) / n + m * (if N ≤ i + j then 1 else 0) := by
  rw [← Nat.add_div hn, ← Nat.mul_add]
  split_ifs with h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr, add_mod_left, mod_eq_of_lt (by omega), Nat.mul_one, Nat.mul_add, hd,
      Nat.add_comm (m * n), add_mul_div_right _ _ hn]
  · rw [mod_eq_of_lt (by omega), Nat.mul_zero, Nat.add_zero]

end Nat

namespace TauCeti

/-! Source: `TauCeti/GroupTheory/SpecificGroups/Cyclic/Log.lean`. -/

section
variable {G : Type*} [Group G] [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- The exponent of `x` with respect to the generator `g` of a finite group: the unique
`i < orderOf g` with `g ^ i = x`. -/
noncomputable def cyclicLog (x : G) : ℕ :=
  ((finEquivZPowers (isOfFinOrder_of_finite g)).symm ⟨x, hg x⟩ : ℕ)

/-- `cyclicLog g hg x` is an exponent of `g` giving `x`. -/
@[simp]
theorem pow_cyclicLog (x : G) : g ^ cyclicLog g hg x = x :=
  pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) ⟨x, hg x⟩

/-- `cyclicLog g hg x` is reduced modulo the order of `g`. -/
theorem cyclicLog_lt (x : G) : cyclicLog g hg x < orderOf g :=
  ((finEquivZPowers (isOfFinOrder_of_finite g)).symm ⟨x, hg x⟩).isLt

/-- The exponent of `g ^ i` is `i` reduced modulo the order of `g`. -/
@[simp]
theorem cyclicLog_pow (i : ℕ) : cyclicLog g hg (g ^ i) = i % orderOf g :=
  congrArg Fin.val (finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) i)

/-- Exponents with respect to `g` add modulo the order of `g`. -/
theorem cyclicLog_mul (x y : G) :
    cyclicLog g hg (x * y) = (cyclicLog g hg x + cyclicLog g hg y) % orderOf g := by
  rw [← cyclicLog_pow, pow_add, pow_cyclicLog, pow_cyclicLog]

/-- A homomorphism of finite cyclic groups sending the generator `g` to `g' ^ d` multiplies
exponents by `d`, modulo the order of `g'`. -/
theorem cyclicLog_map {G' F : Type*} [Group G'] [Finite G'] [FunLike F G G']
    [MonoidHomClass F G G'] (f : F) {g' : G'} (hg' : ∀ x, x ∈ Subgroup.zpowers g') {d : ℕ}
    (hfg : f g = g' ^ d) (x : G) :
    cyclicLog g' hg' (f x) = d * cyclicLog g hg x % orderOf g' := by
  rw [← cyclicLog_pow, pow_mul, ← hfg, ← map_pow, pow_cyclicLog]

end

end TauCeti

namespace Rep.FiniteCyclicGroup

/-! Source: `TauCeti/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic.lean`. -/

open TauCeti groupCohomology

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
  (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  {G' : Type u} [CommGroup G'] [Fintype G'] {B : Rep k G'} (f : G →* G')

private theorem carryCocycle_apply_log {G₀ : Type u} [CommGroup G₀] [Fintype G₀]
    (B₀ : Rep k G₀) (g₀ : G₀) (hg₀ : ∀ x, x ∈ Subgroup.zpowers g₀)
    (x : LinearMap.ker (applyAsHom B₀ g₀ - 𝟙 B₀).hom.toLinearMap) (p : G₀ × G₀) :
    (carryCocycle B₀ g₀ hg₀ x : G₀ × G₀ → B₀) p =
      if orderOf g₀ ≤ cyclicLog g₀ hg₀ p.1 + cyclicLog g₀ hg₀ p.2 then x.val else 0 := by
  obtain ⟨a, b⟩ := p
  conv_lhs =>
    rw [← pow_cyclicLog g₀ hg₀ a, ← pow_cyclicLog g₀ hg₀ b]
  exact carryCocycle_apply_pow B₀ g₀ hg₀ x (cyclicLog_lt _ _ _) (cyclicLog_lt _ _ _)

/-- The pullback of the carry cocycle of `y` along `f`, where `f g = g' ^ d`, at `(x₁, x₂)`:
`φ y` if `d` times the exponents of `x₁` and `x₂` carry modulo the order of `g'`, and `0`
otherwise. -/
private theorem mapCocycles₂_carryCocycle_apply {g' : G'}
    (hg' : ∀ x, x ∈ Subgroup.zpowers g') {d : ℕ} (hfg : f g = g' ^ d) (φ : res f B ⟶ A)
    (y : LinearMap.ker (applyAsHom B g' - 𝟙 B).hom.toLinearMap) (p : G × G) :
    ((mapCocycles₂ f φ).hom (carryCocycle B g' hg' y) : G × G → A) p =
      if orderOf g' ≤ d * cyclicLog g hg p.1 % orderOf g' + d * cyclicLog g hg p.2 % orderOf g' then
        φ.hom y.val else 0 := by
  rw [coe_mapCocycles₂, cochainsMap₂, ModuleCat.ofHom_apply, LinearMap.comp_apply,
    LinearMap.compLeft_apply, Function.comp_apply, LinearMap.funLeft_apply, Prod.map_apply,
    carryCocycle_apply_log, cyclicLog_map g hg f hg' hfg,
    cyclicLog_map g hg f hg' hfg]
  split_ifs
  · rfl
  · exact map_zero _

/-- **Change of group for the periodicity class between finite cyclic groups.** Let
`f : G →* G'` be a homomorphism of finite cyclic groups sending the generator `g` to `g' ^ d`,
where `g'` generates `G'`, let `m` satisfy `d · |G| = m · |G'|`, and let `φ : Res_f B ⟶ A`.
Then `H²(G', B) → H²(G, A)` sends the class of a `g'`-fixed element `y` to the class of the
`g`-fixed element `m • φ y`. For `d = 1` this is inflation along a surjection with kernel of
order `m`. -/
theorem map_groupCohomologyπEven_two_pow {g' : G'} (hg' : ∀ x, x ∈ Subgroup.zpowers g') (d : ℕ)
    (hfg : f g = g' ^ d) (φ : res f B ⟶ A) (m : ℕ) (hm : d * Nat.card G = m * Nat.card G')
    (y : LinearMap.ker (applyAsHom B g' - 𝟙 B).hom.toLinearMap)
    (z : LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) (hz : z.val = m • φ.hom y.val) :
    groupCohomology.map f φ 2 (groupCohomologyπEven B g' hg' 2 even_two y) =
      groupCohomologyπEven A g hg 2 even_two z := by
  rw [groupCohomologyπEven_two_apply, groupCohomologyπEven_two_apply,
    ← LinearMap.comp_apply (groupCohomology.map f φ 2).hom, ← ModuleCat.hom_comp, H2π_comp_map,
    ModuleCat.hom_comp, LinearMap.comp_apply, H2π_eq_iff]
  have hy : B.ρ g' y.val = y.val := sub_eq_zero.mp
    (LinearMap.mem_ker.mp y.prop)
  have hfix : ∀ x : G, A.ρ x (φ.hom y.val) = φ.hom y.val := by
    intro x
    rw [← Rep.hom_comm_apply]
    exact congrArg φ.hom
      ((Representation.mem_invariants_iff_of_forall_mem_zpowers B.ρ g' hg' _).2 hy (f x))
  -- The difference of the two cocycles is the coboundary of `x ↦ -⌊d i(x)/n⌋ • φ y`, where `i(x)`
  -- is the exponent of `x` and `n` is the order of `G'`.
  refine ⟨fun x => -((d * cyclicLog g hg x / orderOf g') • φ.hom y.val), funext fun p => ?_⟩
  symm
  rw [Pi.sub_apply, mapCocycles₂_carryCocycle_apply A g hg f hg' hfg φ y,
    carryCocycle_apply_log, hz]
  simp only [d₁₂, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_nsmul, hfix,
    cyclicLog_mul]
  have hn : d * orderOf g = m * orderOf g' := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, orderOf_eq_card_of_forall_mem_zpowers hg', hm]
  have hk := Nat.mul_div_add_mul_div_add_carry (orderOf_pos g') hn (cyclicLog_lt g hg p.1)
    (cyclicLog_lt g hg p.2)
  have key := congrArg (· • φ.hom y.val) hk
  simp only [add_smul, mul_smul] at key
  generalize φ.hom y.val = b at key ⊢
  split_ifs at key ⊢ <;>
    simp only [zero_smul, one_smul, add_zero, smul_zero, sub_zero, zero_sub] at key ⊢ <;>
    linear_combination (norm := module) key

end Rep.FiniteCyclicGroup

namespace TauCeti

/-! Source: `TauCeti/FieldTheory/GaloisCohomology/Cyclic.lean`. -/

open Rep.FiniteCyclicGroup _root_.groupCohomology

section

attribute [local instance] IsCyclic.commGroup

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

omit [IsGalois K L] in
private theorem exists_cyclicClass_periodic (a : Kˣ) :
    letI : IsCyclic (L ≃ₐ[K] L) := ⟨⟨g, hg⟩⟩
    ∃ x : LinearMap.ker
        (Rep.applyAsHom (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) g - 𝟙 _).hom.toLinearMap,
      x.val = Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap K L : K →* L) a)) ∧
      cyclicClass hg (Additive.ofMul a) =
        groupCohomologyπEven (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) g hg 2 even_two x := by
  unfold cyclicClass
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  refine ⟨_, ?_, rfl⟩
  rfl

section BaseChange

variable {K' M' : Type} [Field K'] [Field M'] [Algebra K K'] [Algebra K' M'] [Algebra K M']
  [IsScalarTower K K' M'] [Algebra L M'] [IsScalarTower K L M'] [FiniteDimensional K' M']
  [IsGalois K' M'] {g' : M' ≃ₐ[K'] M'} (hg' : ∀ σ, σ ∈ Subgroup.zpowers g')

set_option maxHeartbeats 400000 in
/-- **Base change of cyclic classes.** Let `L/K` and `M'/K'` be cyclic Galois extensions with
`K ⊆ K'` and `L ⊆ M'`, whose generators satisfy `g'|_L = g ^ d`. Then the map
`H²(Gal(L/K), Lˣ) → H²(Gal(M'/K'), M'ˣ)` induced by restriction `Gal(M'/K') → Gal(L/K)` and the
inclusion `Lˣ → M'ˣ` sends the class of `a ∈ Kˣ` to the class of
`a ^ (d · [M' : K'] / [L : K])`. -/
theorem map_cyclicClass_baseChange (d : ℕ)
    (hgg' : (g'.restrictScalars K).restrictNormal L = g ^ d) (a : Kˣ) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K L K' M') 2 (cyclicClass hg (Additive.ofMul a)) =
      cyclicClass hg' (Additive.ofMul (Units.map (algebraMap K K' : K →* K') a ^
        (d * Module.finrank K' M' / Module.finrank K L))) := by
  let : IsCyclic (L ≃ₐ[K] L) := ⟨⟨g, hg⟩⟩
  let : IsCyclic (M' ≃ₐ[K'] M') := ⟨⟨g', hg'⟩⟩
  set φ := (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K :
    (M' ≃ₐ[K'] M') →* (M' ≃ₐ[K] M'))
  have hφ : φ g' = g ^ d := hgg'
  -- `g ^ (d · [M' : K']) = φ (g' ^ [M' : K']) = 1`, so the order `[L : K]` of `g` divides
  -- `d · [M' : K']`.
  have hdvd : Module.finrank K L ∣ d * Module.finrank K' M' := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank,
      ← orderOf_eq_card_of_forall_mem_zpowers hg, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hφ,
      ← map_pow, pow_card_eq_one', map_one]
  let m := d * Module.finrank K' M' / Module.finrank K L
  let a' : K'ˣ := Units.map (algebraMap K K' : K →* K') a ^ m
  have hm : d * Nat.card Gal(M'/K') = m * Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, Nat.div_mul_cancel hdvd]
  obtain ⟨x, hx, hcx⟩ := exists_cyclicClass_periodic hg a
  obtain ⟨y, hy, hcy⟩ := exists_cyclicClass_periodic hg' a'
  change groupCohomology.map φ (unitsBaseChangeHom K L K' M') 2 (cyclicClass hg (Additive.ofMul a)) =
    cyclicClass hg' (Additive.ofMul a')
  rw [hcx, hcy]
  have hxy : y.val = m • (unitsBaseChangeHom K L K' M').hom x.val := by
    rw [hx, hy]
    refine Eq.trans ?_ (congrArg (_ • ·) (unitsBaseChangeHom_apply K L K' M' _)).symm
    have hmap : Units.map (algebraMap K' M' : K' →* M') (Units.map (algebraMap K K' : K →* K') a) =
        Units.map (algebraMap L M' : L →* M') (Units.map (algebraMap K L : K →* L) a) :=
      Units.ext <| by
        change algebraMap K' M' (algebraMap K K' (a : K)) =
          algebraMap L M' (algebraMap K L (a : K))
        rw [← IsScalarTower.algebraMap_apply K K' M', ← IsScalarTower.algebraMap_apply K L M']
    simp only [a']
    rw [map_pow, hmap, ofMul_pow, map_nsmul]
  exact map_groupCohomologyπEven_two_pow (Rep.ofMulDistribMulAction Gal(M'/K') M'ˣ)
    g' hg' φ hg d hφ (unitsBaseChangeHom K L K' M') m hm x y hxy

end BaseChange

end

/-! Source: `TauCeti/NumberTheory/LocalField/Frobenius/Basic.lean`. -/

section BaseChange

variable {K L K' L' : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
  [Algebra K K'] [ValuativeExtension K K']
  [Algebra K' L'] [ValuativeExtension K' L'] [FiniteDimensional K' L'] [IsGalois K' L']
  [Algebra K L'] [IsScalarTower K K' L'] [Algebra L L'] [IsScalarTower K L L']
  [ValuativeExtension L L']

/-- **Arithmetic Frobenius under base change.** Let `L/K` and `L'/K'` be finite unramified
extensions with `K ⊆ K'` and `L ⊆ L'`. The arithmetic Frobenius of `L'/K'`, restricted to `L`, is
the power of the arithmetic Frobenius of `L/K` by the residue degree `f(K'/K)`. -/
@[simp]
theorem frobeniusAlgEquiv_restrictScalars_restrictNormal [IsUnramified K L] [IsUnramified K' L'] :
    ((frobeniusAlgEquiv (K := K') (L := L')).restrictScalars K).restrictNormal L =
      frobeniusAlgEquiv (K := K) (L := L) ^ inertiaDegree K K' := by
  let σ := ((frobeniusAlgEquiv (K := K') (L := L')).restrictScalars K).restrictNormal L
  let : Fintype 𝓀[K] := Fintype.ofFinite _
  apply (residueFieldAutEquiv (K := K) (L := L)).injective
  ext x
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  have hφ : residueFieldAutEquiv (frobeniusAlgEquiv (K := K) (L := L)) =
      FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L] := by
    rw [residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
      residueField_toAlgEquiv_frobeniusAlgEquiv]
  rw [map_pow, hφ, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Fintype.card_eq_nat_card, ← natCard_residueField K K', residueFieldAutEquiv_apply,
    MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply,
    ← IsLocalRing.ResidueField.residue_smul]
  -- The iterate of the finite-field Frobenius is the `fun x ↦ x ^ q` of Mathlib, applied.
  beta_reduce
  rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  -- The congruence of the Frobenius of `L'/K'` at `y ∈ 𝒪[L]` descends from `𝒪[L']` to `𝒪[L]`.
  have hσ := valuation_frobeniusAlgEquiv_sub_pow (K := K') (L := L') (algebraMap 𝒪[L] 𝒪[L'] y)
  have hd : algebraMap 𝒪[L] 𝒪[L'] (σ • y - y ^ Nat.card 𝓀[K']) ∈ 𝓂[L'] := by
    refine (Valuation.mem_maximalIdeal_iff (v := valuation L')).2 ?_
    rwa [Valuation.HasExtension.val_algebraMap, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      AlgEquiv.coe_smul_integerRing, map_sub, map_pow, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply,
      ← Valuation.HasExtension.val_algebraMap (vA := valuation L')]
  exact (Valuation.HasExtension.algebraMap_mem_maximalIdeal_iff (valuation L) (valuation L')).mp hd

end BaseChange

end TauCeti

namespace TauCeti.ClassFieldTheory

/-! Source: `TauCeti/NumberTheory/ClassFieldTheory/Brauer/Unramified.lean`. -/

open _root_.groupCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L]

section BaseChange

variable (K' : Type) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']

variable (L' : Type) [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [Algebra K' L'] [ValuativeExtension K' L']
  [FiniteDimensional K' L'] [IsGalois K' L'] [IsUnramified K' L']
  [Algebra K L'] [IsScalarTower K K' L'] [Algebra L L'] [IsScalarTower K L L']
  [ValuativeExtension L L']

/-- **Base change of unramified classes.** Let `K'/K` be an extension of nonarchimedean local
fields, of residue degree `f(K'/K)`, and let `L'/K'` be an unramified layer containing `L`. Then
the map `H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by restriction `Gal(L'/K') → Gal(L/K)`
sends the class of `a ∈ Kˣ` to the class of `a ^ (f(K'/K) · [L' : K'] / [L : K])`. -/
@[simp]
theorem map_unramifiedClass_baseChange (a : Kˣ) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K L K' L') 2 (unramifiedClass K L (Additive.ofMul a)) =
      unramifiedClass K' L' (Additive.ofMul (Units.map (algebraMap K K' : K →* K') a ^
        (inertiaDegree K K' * Module.finrank K' L' / Module.finrank K L))) := by
  -- Arithmetic Frobenius of `L'/K'` restricts to the `f(K'/K)`-th power of that of `L/K`.
  exact map_cyclicClass_baseChange (fun _ ↦ by rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top _)
    (fun _ ↦ by rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top _) _
    frobeniusAlgEquiv_restrictScalars_restrictNormal a

/-- **The unramified invariant under base change.** Let `K'/K` be an extension of nonarchimedean
local fields and let `L'/K'` be an unramified layer containing `L`. Then the map
`H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by restriction `Gal(L'/K') → Gal(L/K)` multiplies
the local invariant by `[K' : K]`. -/
@[simp]
theorem unramifiedInv_map_baseChange (x : H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)) :
    unramifiedInv K' L'
        (groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
          (unitsBaseChangeHom K L K' L') 2 x) =
      Module.finrank K K' • unramifiedInv K L x := by
  obtain ⟨a, rfl⟩ := unramifiedClass_surjective K L x
  obtain ⟨a, rfl⟩ : ∃ b : Kˣ, Additive.ofMul b = a := ⟨a.toMul, rfl⟩
  have : ValuativeExtension K L' := ValuativeExtension.trans K L L'
  -- `f(K'/K) · [L' : K'] = f(L'/K) = f(L/K) · f(L'/L) = [L : K] · f(L'/L)`.
  have hm :
      inertiaDegree K K' * Module.finrank K' L' = Module.finrank K L * inertiaDegree L L' := by
    rw [← IsUnramified.inertiaDegree_eq_finrank, ← IsUnramified.inertiaDegree_eq_finrank,
      ← inertiaDegree_tower, ← inertiaDegree_tower]
  rw [map_unramifiedClass_baseChange K L K' L', unramifiedInv_unramifiedClass,
    unramifiedInv_unramifiedClass, map_pow, toAdd_pow, toAdd_normalizedValuation_algebraMap, hm,
    Nat.mul_div_cancel_left _ Module.finrank_pos, ← AddCircle.coe_nsmul,
    ← ramificationIndex_mul_inertiaDegree K K']
  congr 1
  have hm' : (inertiaDegree K K' * Module.finrank K' L' : ℚ) =
      Module.finrank K L * inertiaDegree L L' := by exact_mod_cast hm
  have hL : (Module.finrank K L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hL' : (Module.finrank K' L' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  linear_combination (-(ramificationIndex K K' * (normalizedValuation K a).toAdd) : ℚ) * hm'

/-- **Unramified classes split by a ground field of multiple degree.** Let `K'/K` be an extension
of nonarchimedean local fields whose degree is a multiple of `[L : K]`, and let `L'/K'` be an
unramified layer containing `L`. Then the map `H²(Gal(L/K), Lˣ) → H²(Gal(L'/K'), L'ˣ)` induced by
restriction `Gal(L'/K') → Gal(L/K)` is zero. -/
theorem map_baseChange_eq_zero_of_finrank_dvd (h : Module.finrank K L ∣ Module.finrank K K')
    (x : H2 (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
      (unitsBaseChangeHom K L K' L') 2 x = 0 := by
  refine (injective_iff_map_eq_zero _).1 (unramifiedInv_injective K' L') _ ?_
  -- The invariant of `x` has order dividing `[L : K]`, hence `[K' : K]`.
  obtain ⟨d, hd⟩ := h
  have hx : Module.finrank K L • unramifiedInv K L x = 0 := by
    rw [← AddSubgroup.torsionBy.nsmul_iff, ← SetLike.mem_coe, ← range_unramifiedInv]
    exact Set.mem_range_self x
  rw [unramifiedInv_map_baseChange, hd, mul_nsmul, hx, nsmul_zero]

end BaseChange

end TauCeti.ClassFieldTheory
