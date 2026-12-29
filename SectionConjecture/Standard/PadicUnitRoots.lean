import SectionConjecture.Standard.HenselianPowerRoots
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-to-residue-characteristic power roots in algebraic p-adic fields

The principal units in an algebraic extension of `ℚ_p` are `q`-divisible for `q ≠ p`.
If the field contains all `q`-power roots of unity, the same holds for all its norm-one
elements: lift the residue class by a root of unity and use Hensel on the remaining factor.
These are the unit-group calculations in Serre, *Local Fields*, Ch. II, §5, and
Ch. IV, §2 (the decomposition into roots of unity and principal units).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsLocalRing Polynomial
open OAI.NumberTheory.Transcendence.Arith.Local

/-- Coprime powers in a subgroup detect membership, by Bézout's identity. -/
theorem mem_subgroup_of_coprime_pow_mem {G : Type*} [CommGroup G] (H : Subgroup G)
    {a b : ℕ} (hab : a.Coprime b) {x : G} (ha : x ^ a ∈ H) (hb : x ^ b ∈ H) : x ∈ H := by
  have h := a.gcd_eq_gcd_ab b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have he : x = (x ^ a) ^ a.gcdA b * (x ^ b) ^ a.gcdB b := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast x b, ← zpow_mul, ← zpow_add, ← h, zpow_one]
  rw [he]
  exact H.mul_mem (H.zpow_mem ha _) (H.zpow_mem hb _)

section RootsOfUnity

variable {F : Type*} [Field F]

/-- A `q`-primary root of unity has a `q`-th root when the field contains a primitive root
of the next `q`-power order. -/
theorem exists_pow_eq_of_pow_prime_pow_eq_one {q : ℕ} (hq : q.Prime)
    (hμ : ∀ n : ℕ, ∃ ζ : F, IsPrimitiveRoot ζ (q ^ n)) {z : F} {n : ℕ}
    (hz : z ^ q ^ n = 1) : ∃ y : F, y ^ q = z := by
  obtain ⟨ζ, hζ⟩ := hμ (n + 1)
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hζq : IsPrimitiveRoot (ζ ^ q) (q ^ n) := by
    exact hζ.pow (pow_pos hq.pos _) (pow_succ' q n)
  obtain ⟨i, -, rfl⟩ := hζq.eq_pow_of_pow_eq_one hz
  exact ⟨ζ ^ i, by rw [pow_right_comm]⟩

/-- All roots of unity have `q`-th roots in a field containing `μ_{q^∞}`. The part of
the order prime to `q` is handled by Bézout's identity. -/
theorem exists_pow_eq_of_pow_eq_one_of_prime_pow_roots {q : ℕ} (hq : q.Prime)
    (hμ : ∀ n : ℕ, ∃ ζ : F, IsPrimitiveRoot ζ (q ^ n)) {z : F} {m : ℕ}
    (hm : m ≠ 0) (hz : z ^ m = 1) : ∃ y : F, y ^ q = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp [zero_pow hm] at hz
  obtain ⟨n, b, hb, hmb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm q hq.ne_one
  have hzb : (z ^ b) ^ q ^ n = 1 := by rw [← pow_mul, mul_comm, ← hmb, hz]
  obtain ⟨y, hy⟩ := exists_pow_eq_of_pow_prime_pow_eq_one hq hμ hzb
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hy
    exact pow_ne_zero b hz0 hy.symm
  let H := (powMonoidHom q : Fˣ →* Fˣ).range
  have hmem : Units.mk0 z hz0 ∈ H := by
    apply mem_subgroup_of_coprime_pow_mem H (hq.coprime_iff_not_dvd.mpr hb).symm
    · exact ⟨Units.mk0 y hy0, Units.ext hy⟩
    · exact ⟨Units.mk0 z hz0, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, congrArg Units.val hw⟩

end RootsOfUnity

variable (p : ℕ) [Fact p.Prime] {F : Type*} [NormedField F] [IsUltrametricDist F]
  [NormedAlgebra ℚ_[p] F] [Algebra.IsAlgebraic ℚ_[p] F]

include p in
/-- The valuation ring of an algebraic normed extension of `ℚ_p` is henselian: it is
integral over the henselian ring of integers of `ℚ_p`. -/
theorem henselianLocalRing_integers_of_isAlgebraic : HenselianLocalRing (integers F) := by
  have : Algebra.IsIntegral (integers ℚ_[p]) (integers F) := inferInstance
  exact OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral (integers ℚ_[p])

/-- Principal units in an algebraic extension of `ℚ_p` have `q`-th roots for `q ≠ p`,
by Hensel's lemma at `1` for `X^q - u`. -/
theorem exists_pow_eq_of_norm_sub_one_lt {q : ℕ} (hq : q.Prime) (hpq : p ≠ q)
    {u : F} (hu : ‖u - 1‖ < 1) : ∃ y : F, y ^ q = u := by
  have := henselianLocalRing_integers_of_isAlgebraic (F := F) p
  have hu1 : ‖u‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (u - 1) (1 : F)
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le hu.le le_rfl)
  let a : integers F := ⟨u, hu1⟩
  have hqU : IsUnit (q : integers F) := (isUnit_natCast p F q).mpr
    (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp h))
  let f : (integers F)[X] := X ^ q - C a
  have hf : f.Monic := monic_X_pow_sub_C _ hq.ne_zero
  have h0 : f.eval 1 ∈ maximalIdeal (integers F) := by
    rw [mem_maximalIdeal_iff_norm]
    simpa [f, a, norm_sub_rev] using hu
  have h1 : IsUnit (f.derivative.eval 1) := by simpa [f, derivative_X_pow] using hqU
  obtain ⟨y, hy, -⟩ := HenselianLocalRing.is_henselian f hf 1 h0 h1
  refine ⟨y, ?_⟩
  have he : y ^ q = a := by simpa [f, sub_eq_zero] using hy
  exact congrArg Subtype.val he

/-- Norm-one elements of an algebraic extension of `ℚ_p` are `q`-th powers if it
contains `μ_{q^∞}` and `q ≠ p`. -/
theorem exists_pow_eq_of_norm_eq_one {q : ℕ} (hq : q.Prime) (hpq : p ≠ q)
    (hμ : ∀ n : ℕ, ∃ ζ : F, IsPrimitiveRoot ζ (q ^ n)) {u : F} (hu : ‖u‖ = 1) :
    ∃ y : F, y ^ q = u := by
  have := henselianLocalRing_integers_of_isAlgebraic (F := F) p
  let a : integers F := ⟨u, hu.le⟩
  have ha : residue _ a ≠ 0 := (residue_ne_zero_iff_isUnit a).mpr (isUnit_iff_norm.mpr hu)
  obtain ⟨m, z, hm, hz, hza⟩ := exists_teich_res p ha
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  have hzF : (z : F) ^ m = 1 := congrArg Subtype.val hz
  have hz1 : ‖(z : F)‖ = 1 := norm_one_of_pow_one hzF hm0
  have hz0 : (z : F) ≠ 0 := norm_ne_zero_iff.mp (hz1.trans_ne one_ne_zero)
  have hclose : ‖u / (z : F) - 1‖ < 1 := by
    rw [div_sub_one hz0, norm_div, hz1, div_one]
    exact residue_eq_iff_norm.mp hza.symm
  obtain ⟨v, hv⟩ := exists_pow_eq_of_norm_sub_one_lt p hq hpq hclose
  obtain ⟨w, hw⟩ := exists_pow_eq_of_pow_eq_one_of_prime_pow_roots hq hμ hm0 hzF
  exact ⟨w * v, by rw [mul_pow, hw, hv, mul_div_cancel₀ _ hz0]⟩

end SectionConjecture.Standard
