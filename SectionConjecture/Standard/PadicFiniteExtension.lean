import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Standard.HenselianExtension
import SectionConjecture.Standard.PadicPowerClasses

/-!
# Finite extensions of a henselian field with a p-valuation

Let `V` be a henselian p-valuation of `K` of p-rank `d`, and `L / K` a finite extension. Then `V`
extends to a henselian p-valuation `W` of `L` of p-rank `d' ≤ [L : K] d`, and
`Lˣ / coreUnits p W` has as many `ℓ`-th power classes as `Kˣ / coreUnits p V`
(`exists_extension_isPValuation`).

* `W` is the integral closure of `V`, so it is henselian.
* A finitely generated `V`-submodule of `W` is free of rank at most `[L : K]`. So `W / pW` has at
  most `#(V / pV) ^ [L : K]` elements (`natCard_quotient_le_pow_finrank`).
* `Kˣ / coreUnits p V` has finite index in `Lˣ / coreUnits p W`: representatives of distinct
  cosets are linearly independent over `K` (`finite_quotient_range_coarseMap`). For a torsion-free
  group the number of `ℓ`-th power classes does not change on passing to a subgroup of finite
  index (`index_range_pow_eq_of_injective`).
-/

open IsLocalRing Module

namespace SectionConjecture.Standard

open FundamentalInequality

/-- For `f : A → B` injective with image of finite index, `A` and `B` have the same number of
`ℓ`-th power classes if `B` has no `ℓ`-torsion. -/
theorem index_range_pow_eq_of_injective {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B)
    (hf : Function.Injective f) [f.range.FiniteIndex] {ℓ : ℕ}
    (hB : Nat.card (powMonoidHom (α := B) ℓ).ker = 1) :
    (powMonoidHom (α := A) ℓ).range.index = (powMonoidHom (α := B) ℓ).range.index := by
  have h := Subgroup.index_range_pow_mul_card_ker f.range ℓ
  have hU : Nat.card (powMonoidHom (α := f.range) ℓ).ker = 1 := by
    rw [Subgroup.card_eq_one, eq_bot_iff] at hB ⊢
    intro x hx
    have h1 : (x : B) ∈ (powMonoidHom (α := B) ℓ).ker := congrArg Subtype.val hx
    exact Subtype.ext (hB h1)
  rw [hU, hB, mul_one, one_mul] at h
  let e := MonoidHom.ofInjective hf
  rw [h, ← Subgroup.index_map_equiv _ e, e.map_range_powMonoidHom ℓ]

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- `x ∈ Kˣ` is a unit of `V[1/p]` exactly when its image in `Lˣ` is a unit of `W[1/p]`. -/
theorem map_mem_coreUnits_iff (hVW : W.comap (algebraMap K L) = V) (p : ℕ) (x : Kˣ) :
    Units.map (algebraMap K L).toMonoidHom x ∈ coreUnits p W ↔ x ∈ coreUnits p V := by
  subst hVW
  simp [mem_coreUnits]

/-- The map `Kˣ / coreUnits p V → Lˣ / coreUnits p W`. -/
def coarseMap (hVW : W.comap (algebraMap K L) = V) (p : ℕ) :
    Kˣ ⧸ coreUnits p V →* Lˣ ⧸ coreUnits p W :=
  QuotientGroup.map _ _ (Units.map (algebraMap K L).toMonoidHom) fun x hx ↦
    (map_mem_coreUnits_iff hVW p x).2 hx

/-- `coarseMap` is injective. -/
theorem coarseMap_injective (hVW : W.comap (algebraMap K L) = V) (p : ℕ) :
    Function.Injective (coarseMap hVW p) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff _).2
    ((map_mem_coreUnits_iff hVW p x).1 ((QuotientGroup.eq_one_iff _).1 hx))

/-- `Kˣ / coreUnits p V` has finite index in `Lˣ / coreUnits p W` for `L / K` finite:
representatives of distinct cosets are linearly independent over `K`, since the terms of a linear
combination have distinct values. -/
theorem finite_quotient_range_coarseMap [FiniteDimensional K L]
    (hVW : W.comap (algebraMap K L) = V) (p : ℕ) :
    Finite ((Lˣ ⧸ coreUnits p W) ⧸ (coarseMap hVW p).range) := by
  have hs : Function.Surjective fun x : Lˣ ↦
      ((x : Lˣ ⧸ coreUnits p W) : (Lˣ ⧸ coreUnits p W) ⧸ (coarseMap hVW p).range) :=
    (QuotientGroup.mk_surjective).comp QuotientGroup.mk_surjective
  choose r hr using hs
  have hli : LinearIndependent K fun i ↦ ((r i : Lˣ) : L) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := valuation_le_valuation_sum (W := W) s (fun i ↦ algebraMap K L (g i) * r i) ?_ hi
    · simp only [Algebra.smul_def] at hg
      rw [hg, map_zero, le_zero_iff, map_eq_zero, mul_eq_zero, map_eq_zero] at h
      exact h.resolve_right (Units.ne_zero _)
    · intro i _ j _ h0 hij
      have h0' : algebraMap K L (g j) * r j ≠ 0 := by
        intro h
        rw [h, map_zero, map_eq_zero] at hij
        exact h0 hij
      have hgi : g i ≠ 0 := by rintro h; simp [h] at h0
      have hgj : g j ≠ 0 := by rintro h; simp [h] at h0'
      -- `g i r i / (g j r j)` is a unit of `W`
      let c : Kˣ := Units.mk0 _ hgi / Units.mk0 _ hgj
      let u : Lˣ := Units.map (algebraMap K L).toMonoidHom c * (r i / r j)
      have hu : W.valuation (u : L) = 1 := by
        have : (u : L) = algebraMap K L (g i) * r i / (algebraMap K L (g j) * r j) := by
          simp only [u, c]
          push_cast
          simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_coe,
            Units.val_div_eq_div_val, Units.val_mk0, map_div₀]
          exact div_mul_div_comm _ _ _ _
        rw [this, map_div₀, hij, div_self ((_root_.map_ne_zero _).2 h0')]
      have huc : u ∈ coreUnits p W := by
        refine ⟨0, ?_, ?_⟩
        · rw [pow_zero, one_mul, ← W.valuation_le_one_iff, hu]
        · rw [pow_zero, one_mul, ← W.valuation_le_one_iff, Units.val_inv_eq_inv_val, map_inv₀, hu,
            inv_one]
      rw [← hr i, ← hr j]
      refine (QuotientGroup.eq.2 (MonoidHom.mem_range.2 ⟨(c : Kˣ ⧸ coreUnits p V), ?_⟩))
      change ((Units.map (algebraMap K L).toMonoidHom c : Lˣ) : Lˣ ⧸ coreUnits p W) =
        (((r i)⁻¹ * r j : Lˣ) : Lˣ ⧸ coreUnits p W)
      refine (QuotientGroup.eq.2 ?_).symm
      convert huc using 1
      simp only [u]
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  exact hli.finite

/-- A finite set of elements of `W / pW` has at most `#(V / pV) ^ [L : K]` elements: lifts to `W`
span a free `V`-module of rank at most `[L : K]`. -/
theorem card_finset_quotient_le [FiniteDimensional K L] (hVW : W.comap (algebraMap K L) = V)
    (n : ℕ) [Finite (V ⧸ Ideal.span {(n : V)})] (S : Finset (W ⧸ Ideal.span {(n : W)})) :
    S.card ≤ Nat.card (V ⧸ Ideal.span {(n : V)}) ^ finrank K L := by
  let : Algebra V W := (toMap hVW).toAlgebra
  have : IsScalarTower V W L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hinj : Function.Injective (algebraMap V W) := fun x y h ↦
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
  have : IsTorsionFree V W := isTorsionFree_iff_algebraMap_injective.2 hinj
  choose l hl using Ideal.Quotient.mk_surjective (I := Ideal.span {(n : W)})
  let M : Submodule V W := Submodule.span V (l '' S)
  have : Module.Finite V M := .span_of_finite V (S.finite_toSet.image l)
  have : Flat V M := Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Free V M := free_of_flat_of_isLocalRing
  let b := finBasis V M
  have hr : finrank V M ≤ finrank K L := by
    have h1 : LinearIndependent V fun i ↦ ((b i : W) : L) :=
      (b.linearIndependent.map' M.subtype (Submodule.ker_subtype _)).map'
        (IsScalarTower.toAlgHom V W L).toLinearMap
        (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    simpa using (LinearIndependent.iff_fractionRing V K).1 h1 |>.fintype_card_le_finrank
  have hle : Ideal.span {(n : V)} ≤ (Ideal.span {(n : W)}).comap (algebraMap V W) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  let q := Ideal.quotientMap (Ideal.span {(n : W)}) (algebraMap V W) hle
  let g (c : Fin (finrank V M) → V ⧸ Ideal.span {(n : V)}) : W ⧸ Ideal.span {(n : W)} :=
    ∑ i, q (c i) * Ideal.Quotient.mk _ (b i : W)
  have hg : (S : Set (W ⧸ Ideal.span {(n : W)})) ⊆ Set.range g := by
    intro s hs
    have hm : l s ∈ M := Submodule.subset_span ⟨s, hs, rfl⟩
    refine ⟨fun i ↦ Ideal.Quotient.mk _ (b.repr ⟨_, hm⟩ i), ?_⟩
    have h := congrArg (fun x : M ↦ Ideal.Quotient.mk (Ideal.span {(n : W)}) (x : W))
      (b.sum_repr ⟨_, hm⟩)
    refine Eq.trans ?_ (h.trans (hl s))
    simp only [g, q, Ideal.quotientMap_mk, Submodule.coe_sum, Submodule.coe_smul, map_sum,
      Algebra.smul_def, map_mul]
  have h := Set.ncard_le_ncard hg (Set.finite_range g)
  rw [Set.ncard_coe_finset, ← Set.image_univ] at h
  refine h.trans ((Set.ncard_image_le Set.finite_univ).trans ?_)
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos hr

/-- `W / nW` is finite with at most `#(V / nV) ^ [L : K]` elements. -/
theorem natCard_quotient_le_pow_finrank [FiniteDimensional K L]
    (hVW : W.comap (algebraMap K L) = V) (n : ℕ) [Finite (V ⧸ Ideal.span {(n : V)})] :
    Finite (W ⧸ Ideal.span {(n : W)}) ∧ Nat.card (W ⧸ Ideal.span {(n : W)}) ≤
      Nat.card (V ⧸ Ideal.span {(n : V)}) ^ finrank K L := by
  have hfin : Finite (W ⧸ Ideal.span {(n : W)}) := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (W ⧸ Ideal.span {(n : W)})
      (Nat.card (V ⧸ Ideal.span {(n : V)}) ^ finrank K L + 1)
    have := card_finset_quotient_le hVW n S
    omega
  have := Fintype.ofFinite (W ⧸ Ideal.span {(n : W)})
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card (α := W ⧸ _)]
  exact card_finset_quotient_le hVW n Finset.univ

/-- A valuation ring lying over a henselian valuation ring in an algebraic extension is
henselian. -/
theorem henselianLocalRing_of_comap_eq [Algebra.IsAlgebraic K L] [HenselianLocalRing V]
    (hVW : W.comap (algebraMap K L) = V) : HenselianLocalRing W := by
  let : Algebra V W := (toMap hVW).toAlgebra
  have : IsScalarTower V W L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral V W := ⟨fun x ↦
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom V W L) Subtype.val_injective).1
      (isIntegral_of_mem_of_henselian hVW x.2)⟩
  exact OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral (R := V) (B := W)

/-- The order of a finite abelian group killed by `p` is a power of `p`. -/
theorem exists_natCard_eq_pow (p : ℕ) [Fact p.Prime] {Q : Type*} [AddCommGroup Q] [Finite Q]
    (h : ∀ x : Q, p • x = 0) : ∃ d, Nat.card Q = p ^ d := by
  let : Module (ZMod p) Q := AddCommGroup.zmodModule h
  have : Module.Finite (ZMod p) Q := .of_finite
  exact ⟨finrank (ZMod p) Q, by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q), Nat.card_zmod]⟩

/-- **Finite extensions of a henselian p-valued field.** A henselian p-valuation `V` of `K` of
p-rank `d` extends to a henselian p-valuation `W` of a finite extension `L`, of p-rank at most
`[L : K] d`. The groups `Kˣ / coreUnits p V` and `Lˣ / coreUnits p W` have the same number of
`ℓ`-th power classes. -/
theorem exists_extension_isPValuation {p d : ℕ} [Fact p.Prime] [FiniteDimensional K L]
    [HenselianLocalRing V] (hV : IsPValuation p d V) :
    ∃ (W : ValuationSubring L) (d' : ℕ), HenselianLocalRing W ∧ IsPValuation p d' W ∧
      d' ≤ finrank K L * d ∧ ∀ ℓ : ℕ, ℓ ≠ 0 →
        (powMonoidHom (α := Kˣ ⧸ coreUnits p V) ℓ).range.index =
          (powMonoidHom (α := Lˣ ⧸ coreUnits p W) ℓ).range.index := by
  have hp : p.Prime := Fact.out
  have := hV.charZero
  obtain ⟨W, hVW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension V (algebraMap K L)
  have := (finite_and_not_isUnit_of_natCard_eq hp hV.pos hV.card_quotient).1
  obtain ⟨hfin, hle⟩ := natCard_quotient_le_pow_finrank hVW p
  obtain ⟨d', hcard⟩ := exists_natCard_eq_pow p (Q := W ⧸ Ideal.span {(p : W)}) fun x ↦ by
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : W)})),
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
  have hdd' : d ≤ d' := by
    have h := natCard_quotient_comap_le (algebraMap K L) W p (Nat.cast_ne_zero.2 hp.ne_zero)
    rw [hVW, hV.card_quotient, hcard] at h
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 h
  refine ⟨W, d', henselianLocalRing_of_comap_eq hVW,
    ⟨charZero_of_injective_algebraMap (algebraMap K L).injective, hV.pos.trans_le hdd', hcard⟩,
    ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [hcard, hV.card_quotient, ← pow_mul, mul_comm d] at hle
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  · have := finite_quotient_range_coarseMap hVW p
    have : (coarseMap hVW p).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact index_range_pow_eq_of_injective (coarseMap hVW p) (coarseMap_injective hVW p)
      (natCard_ker_pow_quotient_coreUnits p W hℓ)

end SectionConjecture.Standard
