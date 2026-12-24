/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti, commit 60d20a3f9e61779462285003ca03dae654693043,
files `TauCeti/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic.lean` and
`TauCeti/Data/Nat/Carry.lean`.
-/
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Change of group for the periodicity class of a finite cyclic group

The current Tau Ceti `map_groupCohomologyπEven_two` allows a homomorphism `f : G →* G'` of finite
cyclic groups sending the generator `g` to a power `g' ^ d` of the generator `g'`; the pinned
version has only `d = 1`. This file ports the general statement as
`Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two_of_eq_pow`, with the exponent function
`cyclicLog` and the value lemma `carryCocycle_apply` of the current file.

Port note: the pinned file keeps its exponent function and the carry cochain private. The
definitions here are the same terms, so the values of the pinned `carryCocycle` are computed by
unfolding (`carryCocycle_apply`).
-/

universe u

open CategoryTheory groupCohomology

namespace Nat

/-- **The carry under a change of modulus.** If `d * N = m * n`, then for `i, j < N` the scaled
quotients `d * i / n` and `d * j / n` and the carry modulo `n` add up to the scaled quotient of
`(i + j) mod N` plus `m` times the carry modulo `N`. -/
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

namespace Rep.FiniteCyclicGroup

section Log

variable {G : Type u} [Group G] [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- The exponent of `x` with respect to the generator `g`: the unique `i < orderOf g` with
`g ^ i = x`. -/
noncomputable def cyclicLog (x : G) : ℕ :=
  ((finEquivZPowers (isOfFinOrder_of_finite g)).symm ⟨x, hg x⟩ : ℕ)

theorem pow_cyclicLog (x : G) : g ^ cyclicLog g hg x = x :=
  pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) ⟨x, hg x⟩

theorem cyclicLog_lt (x : G) : cyclicLog g hg x < orderOf g :=
  ((finEquivZPowers (isOfFinOrder_of_finite g)).symm ⟨x, hg x⟩).2

theorem cyclicLog_pow (i : ℕ) : cyclicLog g hg (g ^ i) = i % orderOf g :=
  congrArg Fin.val (finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) i)

theorem cyclicLog_mul (x y : G) :
    cyclicLog g hg (x * y) = (cyclicLog g hg x + cyclicLog g hg y) % orderOf g := by
  rw [← cyclicLog_pow, pow_add, pow_cyclicLog, pow_cyclicLog]

/-- If `f g = g' ^ d`, the exponent of `f x` with respect to `g'` is `d` times that of `x`, modulo
the order of `g'`. -/
theorem cyclicLog_map {G' : Type u} [Group G'] [Finite G'] (f : G →* G') {g' : G'}
    (hg' : ∀ x, x ∈ Subgroup.zpowers g') {d : ℕ} (hfg : f g = g' ^ d) (x : G) :
    cyclicLog g' hg' (f x) = d * cyclicLog g hg x % orderOf g' := by
  rw [← cyclicLog_pow, pow_mul, ← hfg, ← map_pow, pow_cyclicLog]

end Log

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] (A : Rep k G) (g : G)
  (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- The values of the carry cocycle: `a` if the exponents of `x` and `y` carry, and `0`
otherwise. -/
theorem carryCocycle_apply (x : LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap)
    (p : G × G) :
    (carryCocycle A g hg x : G × G → A) p =
      if orderOf g ≤ cyclicLog g hg p.1 + cyclicLog g hg p.2 then x.val else 0 := by
  -- The pinned carry cochain is private; it is this `LinearMap.pi`, with the same exponents.
  change (LinearMap.pi fun q : G × G =>
      if orderOf g ≤ cyclicLog g hg q.1 + cyclicLog g hg q.2 then LinearMap.id else 0 :
        A →ₗ[k] G × G → A) x.val p = _
  simp only [LinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype G] in
private theorem ρ_apply_of_mem_ker' (x : LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) :
    A.ρ g x.1 = x.1 := by
  have := x.2
  rw [LinearMap.mem_ker] at this
  simpa [sub_hom, sub_eq_zero] using this

variable {G' : Type u} [CommGroup G'] [Fintype G'] {B : Rep k G'} (f : G →* G')

/-- The pullback of the carry cocycle of `y` along `f`, where `f g = g' ^ d`, at `(x₁, x₂)`:
`φ y` if `d` times the exponents of `x₁` and `x₂` carry modulo the order of `g'`, and `0`
otherwise. -/
private theorem mapCocycles₂_carryCocycle_apply_of_eq_pow {g' : G'}
    (hg' : ∀ x, x ∈ Subgroup.zpowers g') {d : ℕ} (hfg : f g = g' ^ d) (φ : res f B ⟶ A)
    (y : LinearMap.ker (applyAsHom B g' - 𝟙 B).hom.toLinearMap) (p : G × G) :
    ((mapCocycles₂ f φ).hom (carryCocycle B g' hg' y) : G × G → A) p =
      if orderOf g' ≤ d * cyclicLog g hg p.1 % orderOf g' + d * cyclicLog g hg p.2 % orderOf g' then
        φ.hom y.val else 0 := by
  rw [coe_mapCocycles₂, cochainsMap₂, ModuleCat.ofHom_apply, LinearMap.comp_apply,
    LinearMap.compLeft_apply, Function.comp_apply, LinearMap.funLeft_apply, Prod.map_apply,
    carryCocycle_apply, cyclicLog_map g hg f hg' hfg,
    cyclicLog_map g hg f hg' hfg]
  split_ifs
  · rfl
  · exact map_zero _

/-- **Change of group for the periodicity class between finite cyclic groups.** Let
`f : G →* G'` be a homomorphism of finite cyclic groups sending the generator `g` to `g' ^ d`,
where `g'` generates `G'`, let `m` satisfy `d · |G| = m · |G'|`, and let `φ : Res_f B ⟶ A`.
Then `H²(G', B) → H²(G, A)` sends the class of a `g'`-fixed element `y` to the class of the
`g`-fixed element `m • φ y`. For `d = 1` this is inflation along a surjection with kernel of
order `m` (the pinned `map_groupCohomologyπEven_two`). -/
theorem map_groupCohomologyπEven_two_of_eq_pow {g' : G'} (hg' : ∀ x, x ∈ Subgroup.zpowers g')
    (d : ℕ) (hfg : f g = g' ^ d) (φ : res f B ⟶ A) (m : ℕ) (hm : d * Nat.card G = m * Nat.card G')
    (y : LinearMap.ker (applyAsHom B g' - 𝟙 B).hom.toLinearMap)
    (z : LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) (hz : z.val = m • φ.hom y.val) :
    groupCohomology.map f φ 2 (groupCohomologyπEven B g' hg' 2 even_two y) =
      groupCohomologyπEven A g hg 2 even_two z := by
  rw [groupCohomologyπEven_two_apply, groupCohomologyπEven_two_apply,
    ← LinearMap.comp_apply (groupCohomology.map f φ 2).hom, ← ModuleCat.hom_comp, H2π_comp_map,
    ModuleCat.hom_comp, LinearMap.comp_apply, H2π_eq_iff]
  have hy := ρ_apply_of_mem_ker' B g' y
  have hfix : ∀ x : G, A.ρ x (φ.hom y.val) = φ.hom y.val := by
    intro x
    rw [← Rep.hom_comm_apply]
    exact congrArg φ.hom
      ((Representation.mem_invariants_iff_of_forall_mem_zpowers B.ρ g' hg' _).2 hy (f x))
  -- The difference of the two cocycles is the coboundary of `x ↦ -⌊d i(x)/n⌋ • φ y`, where `i(x)`
  -- is the exponent of `x` and `n` is the order of `G'`.
  refine ⟨fun x => -((d * cyclicLog g hg x / orderOf g') • φ.hom y.val), funext fun p => ?_⟩
  rw [Pi.sub_apply, mapCocycles₂_carryCocycle_apply_of_eq_pow A g hg f hg' hfg φ y,
    carryCocycle_apply, hz]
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
    linear_combination (norm := module) (-1 : ℤ) • key

end Rep.FiniteCyclicGroup
