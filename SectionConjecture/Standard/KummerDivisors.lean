import SectionConjecture.PartI.MarkedTests
import SectionConjecture.Standard.TatePairing
import SectionConjecture.Standard.KummerCharacters

/-!
# Kummer theory on the geometric curve

An input of `Standard.card_hom_rootsOfUnity_eq_card_torsionBy`
(`Standard/GeometricAbelianization.lean`): the continuous characters `Δ_X → μ_m` are as many as
the points of `J_X(K̄)[m]`. Let `L = K̄(X)` be the function field of the geometric curve. The count
goes through the **Kummer group**

`{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m`

in two steps:

* `card_hom_rootsOfUnity_eq_card_kummerGroup` (**standard result**, proved in
  `Standard/KummerCharacters.lean`): Kummer theory for the unramified cyclic covers of `X_{K̄}`.
  The character of `a^{1/m}` is unramified exactly when `m ∣ div a`.
* `AbelIso.card_kummerGroup` (proved): for Abel data `Pic⁰(L) ≅ A` over an algebraically closed
  field, `a ↦ ∑ (div a / m)` identifies the Kummer group with `A[m]`. Its kernel is `(Lˣ)^m`
  because a function without zeros and poles is a constant, and constants are `m`-th powers.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.Divisor SectionConjecture.AbelKummer
open scoped TensorProduct

noncomputable section

section Kummer

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- The units of `L` whose divisor is divisible by `m`: `div a ∈ m · Div(L)`. -/
def divisibleUnits (hL : IsFunctionField k L) (m : ℕ) : Subgroup Lˣ where
  carrier := {a | ∀ R : TauCeti.Place k L, (m : ℤ) ∣ (principal hL a).coeff R}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb R
    rw [principal_mul, AlgebraicGeometry.WeilDivisor.coeff_add]
    exact dvd_add (ha R) (hb R)
  inv_mem' := by
    intro a ha R
    rw [principal_inv, AlgebraicGeometry.WeilDivisor.coeff_neg]
    exact (ha R).neg_right

/-- The Kummer group `{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m`. -/
abbrev KummerGroup (hL : IsFunctionField k L) (m : ℕ) : Type :=
  divisibleUnits hL m ⧸ (powMonoidHom m : Lˣ →* Lˣ).range.subgroupOf (divisibleUnits hL m)

variable {hL : IsFunctionField k L} {m : ℕ}

theorem mem_divisibleUnits {a : Lˣ} :
    a ∈ divisibleUnits hL m ↔ ∀ R : TauCeti.Place k L, (m : ℤ) ∣ (principal hL a).coeff R :=
  Iff.rfl

/-- The divisor `div a / m` of a unit whose divisor is divisible by `m`. -/
def divisorQuot (a : divisibleUnits hL m) : TauCeti.Divisor k L :=
  Finsupp.mapRange (fun n : ℤ ↦ n / (m : ℤ)) (Int.zero_ediv _) (principal hL a)

theorem zsmul_divisorQuot (a : divisibleUnits hL m) :
    (m : ℤ) • divisorQuot a = principal hL a := by
  ext R
  rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul]
  exact Int.mul_ediv_cancel' (a.2 R)

theorem eq_of_zsmul_eq (hm : m ≠ 0) {D E : TauCeti.Divisor k L}
    (h : (m : ℤ) • D = (m : ℤ) • E) : D = E := by
  ext R
  have := congrArg (fun D ↦ AlgebraicGeometry.WeilDivisor.coeff D R) h
  simp only [AlgebraicGeometry.WeilDivisor.coeff_zsmul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hm) this

theorem divisorQuot_mul (hm : m ≠ 0) (a b : divisibleUnits hL m) :
    divisorQuot (a * b) = divisorQuot a + divisorQuot b :=
  eq_of_zsmul_eq hm (by
    rw [zsmul_divisorQuot, smul_add, zsmul_divisorQuot, zsmul_divisorQuot, Subgroup.coe_mul,
      principal_mul])

end Kummer

namespace AbelIso

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
  {hL : IsFunctionField k L} {A : Type*} [AddCommGroup A] (ab : AbelIso hL A)

/-- The map `a ↦ ∑ (div a / m)` from the units with divisor divisible by `m` to `A[m]`. -/
def kummerHom {m : ℕ} (hm : m ≠ 0) :
    divisibleUnits hL m →* Multiplicative (AddSubgroup.torsionBy A (m : ℤ)) where
  toFun a := Multiplicative.ofAdd ⟨abelSum ab.α (divisorQuot a), by
    apply (Submodule.mem_torsionBy_iff _ _).2
    rw [← map_zsmul, zsmul_divisorQuot, ab.abelSum_principal]⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have h : divisorQuot (1 : divisibleUnits hL m) = 0 :=
      eq_of_zsmul_eq hm (by rw [zsmul_divisorQuot, smul_zero]; exact principal_one hL)
    simp [h]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp [divisorQuot_mul hm]

omit [IsAlgClosed k] in
theorem kummerHom_surjective {m : ℕ} (hm : m ≠ 0) : Function.Surjective (ab.kummerHom hm) := by
  intro y
  obtain ⟨D, hD, hDy⟩ := ab.exists_abelSum (y.toAdd : A)
  have hy : (m : ℤ) • (y.toAdd : A) = 0 := (Submodule.mem_torsionBy_iff _ _).1 y.toAdd.2
  obtain ⟨f, hf⟩ := ab.exists_principal ((m : ℤ) • D)
    (by rw [degree_zsmul, hD, mul_zero]) (by rw [map_zsmul, hDy, hy])
  have hfm : f ∈ divisibleUnits hL m := fun R ↦ by
    rw [hf, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    exact dvd_mul_right _ _
  refine ⟨⟨f, hfm⟩, ?_⟩
  have hq : divisorQuot (⟨f, hfm⟩ : divisibleUnits hL m) = D :=
    eq_of_zsmul_eq hm (by rw [zsmul_divisorQuot]; exact hf)
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change abelSum ab.α (divisorQuot (⟨f, hfm⟩ : divisibleUnits hL m)) = _
  rw [hq, hDy]

theorem ker_kummerHom {m : ℕ} (hm : m ≠ 0) :
    (ab.kummerHom hm).ker =
      (powMonoidHom m : Lˣ →* Lˣ).range.subgroupOf (divisibleUnits hL m) := by
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  have hval : ab.kummerHom hm a = 1 ↔ abelSum ab.α (divisorQuot a) = 0 := by
    constructor
    · intro h
      exact congrArg (fun z ↦ ((Multiplicative.toAdd z : AddSubgroup.torsionBy A (m : ℤ)) : A)) h
    · intro h
      apply Multiplicative.toAdd.injective
      exact Subtype.ext h
  rw [hval]
  constructor
  · intro h
    have hdeg : degree (divisorQuot a) = 0 := by
      have h1 := degree_principal hL (a : Lˣ)
      rw [← zsmul_divisorQuot, degree_zsmul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hm)
    obtain ⟨g, hg⟩ := ab.exists_principal _ hdeg h
    have hpg : principal hL (a : Lˣ) = principal hL (g ^ m) := by
      rw [← zsmul_divisorQuot, ← hg, ← principal_zpow, zpow_natCast]
    obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hL hpg
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) (Nat.pos_of_ne_zero hm)
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hd
      exact c.ne_zero hd.symm
    refine ⟨Units.mk0 (algebraMap k L d) ((map_ne_zero _).mpr hd0) * g, ?_⟩
    apply Units.ext
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, mul_pow,
      ← map_pow, hd, hc, Units.val_pow_eq_pow_val]
  · rintro ⟨b, hb⟩
    have hq : divisorQuot a = principal hL b :=
      eq_of_zsmul_eq hm (by
        rw [zsmul_divisorQuot, ← hb, powMonoidHom_apply, ← zpow_natCast, principal_zpow])
    rw [hq, ab.abelSum_principal]

include ab in
/-- **The Kummer group is the `m`-torsion.** For Abel data `Pic⁰(L) ≅ A` over an algebraically
closed field, `a ↦ ∑ (div a / m)` induces
`{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m ≅ A[m]`. -/
theorem card_kummerGroup {m : ℕ} (hm : m ≠ 0) :
    Nat.card (KummerGroup hL m) = Nat.card (AddSubgroup.torsionBy A (m : ℤ)) := by
  have e := (QuotientGroup.quotientMulEquivOfEq (ab.ker_kummerHom hm)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (ab.kummerHom_surjective hm))
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_congr Multiplicative.toAdd)

end AbelIso

section Geometric

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- **Standard result.** Kummer theory for the unramified cyclic covers of the geometric curve.
Let `F/K` be the function field of a curve `X` over a field of characteristic zero, `K̄` the
algebraic closure of `K` in `Ω`, `L = Frac(K̄ ⊗_K F)` the function field of `X_{K̄}`, and `m ≥ 1`.
Then the homomorphisms `χ : Δ_X → μ_m(K̄)` with open kernel, that is the continuous ones, are as
many as the elements of the Kummer group `{a ∈ Lˣ : div a ∈ m · Div(L)} / (Lˣ)^m`.

The inertia groups fix `K̄`, and constant extensions are unramified, so `Δ_X = Gal(Ω_X / F K̄)`,
where `Ω_X` is the maximal extension of `F K̄ ≅ L` (`ConstantExtension.compositum`) in `Ω`
unramified at every place. As `μ_m ⊆ K̄ ⊆ L`, Kummer theory makes `a ↦ (σ ↦ σ(a^{1/m})/a^{1/m})`
a bijection from `Lˣ / (Lˣ)^m` onto the continuous characters `Gal(Ω/L) → μ_m` (S. Lang,
*Algebra*, rev. 3rd ed., GTM 211, Springer, 2002, Chapter VI, §8, Theorem 8.1). The character of `a`
kills the inertia groups exactly when `L(a^{1/m})/L` is unramified at every place, that is, when
`m ∣ ord_R a` for every place `R` (H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed.,
GTM 254, Springer, 2009, Proposition 3.7.3: `e = m / gcd(m, ord_R a)` for a radical of exact
degree `m`). See also J. S. Milne, *Étale cohomology*, Princeton, 1980, Chapter III,
Proposition 4.11, and the proof of Lemma III.9.2 of J. S. Milne, *Abelian Varieties* (v2.00, 2008).

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies. Mathlib's
`FieldTheory/KummerExtension.lean` treats one cyclic extension `K[X]/(X^n - a)`
(`autAdjoinRootXPowSubCEquiv`), not the duality with the characters of the absolute Galois group.
TauCeti has the ramification of `y^n = u`: `Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord` and
`Place.div_gcd_ord_dvd_ramificationIdx_of_pow_eq`. Nothing relates the characters of `Δ_X` to
radicals. -/
theorem card_hom_rootsOfUnity_eq_card_kummerGroup (hF : IsCurveFunctionField K F) (m : ℕ)
    (hm : 0 < m) (L : Type) [Field L] [Algebra (Kbar K F) L] [Algebra (Kbar K F ⊗[K] F) L]
    [IsScalarTower (Kbar K F) (Kbar K F ⊗[K] F) L] [IsFractionRing (Kbar K F ⊗[K] F) L]
    (hL : IsFunctionField (Kbar K F) L) :
    Nat.card {χ : (pi1Res K F).ker →* rootsOfUnity m (Kbar K F) //
        IsOpen (χ.ker : Set (pi1Res K F).ker)} =
      Nat.card (KummerGroup hL m) :=
  KummerCharacters.card_chars_eq_card_quotient hF m hm L (divisibleUnits hL m) fun a ↦
    mem_divisibleUnits.trans (forall_congr' fun R ↦ by rw [coeff_principal])

end Geometric

end

end SectionConjecture.Standard
