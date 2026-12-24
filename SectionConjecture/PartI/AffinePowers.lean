import SectionConjecture.PartI.AffineBlocks

/-!
# Powers of affine blocks

In draft §5 (`sec:metrotower`, splitglobal.tex lines 297–308), taking a `p`-th power
raises the level of the translation by at least one. The same estimate on the
geometric sum gives injectivity of all positive power maps on `p^u T ⋊ H`.
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.Affine

open Matrix

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (Lin p d)} {u : ℕ}

section

variable (hcong : ∀ h ∈ H, ∀ i j, (p : ℤ_[p]) ^ (u + 1) ∣ (h.val - 1) i j)
include hcong

/-- On a column at level `r`, the geometric sum of §5, lines 305–307 acts as
multiplication by `n` modulo `p^(u+1+r)`. -/
theorem DivCol.geom_sum_mul_sub {h : Lin p d} (hh : h ∈ H) {r : ℕ} {a : Col p d}
    (ha : DivCol r a) (n : ℕ) :
    DivCol (u + 1 + r) ((∑ i ∈ Finset.range n, h.val ^ i) * a - n • a) := by
  rw [Matrix.sum_mul, show n • a = ∑ _i ∈ Finset.range n, a by simp, ← Finset.sum_sub_distrib]
  intro i
  rw [Matrix.sum_apply]
  refine Finset.dvd_sum fun k _ => ?_
  rw [← Units.val_pow_eq_pow_val]
  exact ha.mul_sub (hcong _ (H.pow_mem hh k)) i

/-- The `p^j`-th powers in `P` have translation in `p^(u+j) T` (§5, lines 303–307). -/
theorem block_pow_mem {h : Lin p d} (hh : h ∈ H) {a : Col p d} (ha : DivCol u a) (j : ℕ) :
    h ^ (p ^ j) ∈ H ∧ ∃ b : Col p d, DivCol (u + j) b ∧
      block h a ^ (p ^ j) = block (h ^ (p ^ j)) b := by
  induction j with
  | zero =>
    simp only [pow_zero, pow_one, Nat.add_zero]
    exact ⟨hh, a, ha, rfl⟩
  | succ j ih =>
    obtain ⟨hhj, b, hb, he⟩ := ih
    refine ⟨H.pow_mem hh _, ?_⟩
    rw [pow_succ p j, pow_mul, he, block_pow, pow_mul]
    refine ⟨_, ?_, rfl⟩
    have hpb : DivCol (u + j + 1) (p • b) := by
      intro i
      rw [Matrix.smul_apply, nsmul_eq_mul, pow_succ']
      exact mul_dvd_mul_left _ (hb i)
    have hsub := hb.geom_sum_mul_sub hcong hhj p
    simpa only [sub_add_cancel, Nat.add_assoc] using
      (hsub.weaken (u := u + j + 1) (by omega)).add hpb

-- When n divides p in ℤ_[p], cancelling n costs at most one level of divisibility.
private theorem eq_zero_of_geom_sum_mul (hu : 1 ≤ u) {h : Lin p d} (hh : h ∈ H)
    {n : ℕ} (hn : n ≠ 0) (hd : (n : ℤ_[p]) ∣ (p : ℤ_[p])) {z : Col p d}
    (hz : (∑ i ∈ Finset.range n, h.val ^ i) * z = 0) : z = 0 := by
  have hall (r : ℕ) : DivCol r z := by
    induction r with
    | zero => exact DivCol.level_zero z
    | succ r ih =>
      have hdz := ih.geom_sum_mul_sub hcong hh n
      rw [hz, zero_sub] at hdz
      intro i
      have hi := hdz.weaken (u := r + 2) (by omega) i
      rw [Matrix.neg_apply, dvd_neg, Matrix.smul_apply, nsmul_eq_mul, pow_succ'] at hi
      exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hn : (n : ℤ_[p]) ≠ 0)).mp
        ((mul_dvd_mul_right hd _).trans hi)
  ext i j
  change z i () = 0
  by_contra hi
  exact (Nat.not_succ_le_self _) ((PadicInt.mem_span_pow_iff_le_valuation _ hi _).mp
    (Ideal.mem_span_singleton.mpr (hall _ i)))

private theorem pow_injective_of_dvd (hu : 1 ≤ u) (hH : IsMulTorsionFree H)
    {n : ℕ} (hn : n ≠ 0) (hd : (n : ℤ_[p]) ∣ (p : ℤ_[p])) :
    Function.Injective (fun x : group H u => x ^ n) := by
  intro x y e
  have he : (x : Big p d) ^ n = (y : Big p d) ^ n := congrArg Subtype.val e
  obtain ⟨h, hh, a, _, hx⟩ := exists_block x.property
  obtain ⟨k, hk, b, _, hy⟩ := exists_block y.property
  rw [hx, hy, block_pow, block_pow, block_eq_iff] at he
  have hk' : (⟨h, hh⟩ : H) = ⟨k, hk⟩ := pow_left_injective hn (Subtype.ext he.1)
  have : h = k := congrArg Subtype.val hk'
  subst k
  apply Subtype.ext
  rw [hx, hy, block_eq_iff]
  refine ⟨rfl, sub_eq_zero.mp (eq_zero_of_geom_sum_mul hcong hu hh hn hd ?_)⟩
  rw [Matrix.mul_sub, he.2, sub_self]

end

/-- Torsion-freeness in §5, lines 297–301. For `u ≥ 1`, all positive powers are injective
on `p^u T ⋊ H` when they are injective on `H` and `H` acts trivially modulo `p^(u+1)`. -/
theorem group_torsionFree (hu : 1 ≤ u) (hH : IsMulTorsionFree H)
    (hcong : ∀ h ∈ H, ∀ i j, (p : ℤ_[p]) ^ (u + 1) ∣ (h.val - 1) i j) :
    IsMulTorsionFree (group H u) where
  pow_left_injective n hn := by
    have hp : p.Prime := Fact.out
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hunit : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hm))
    have hinj := (pow_injective_of_dvd hcong hu hH hp.ne_zero dvd_rfl).iterate e
    rw [pow_iterate] at hinj
    have hm0 : m ≠ 0 := Nat.cast_ne_zero.mp hunit.ne_zero
    simpa only [pow_mul, Function.comp_def] using
      (pow_injective_of_dvd hcong hu hH hm0 hunit.dvd).comp hinj

end SectionConjecture.PartI.Affine
