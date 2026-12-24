import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation subrings of rank one

A valuation subring of a field has rank one when it is a coatom: the field is the only
valuation subring strictly containing it. This file collects the criteria used for the Gauss
valuations of `Standard.GaussValuation` and the collars of Phase 2.

* `mem_of_forall_mul_pow_mem`: at rank one, an element with bounded powers is integral.
* `exists_mul_pow_mem_of_isCoatom`: at rank one, the powers of a topologically nilpotent element
  clear the denominator of any element.
* `exists_valuation_coeff_eq_mul_pow`: the value of a nonzero root of a polynomial is a
  quotient of values of two of its coefficients, up to a power.
* `isCoatom_of_valuation_pow_eq`: a valuation subring that agrees on a subfield with one of
  rank one, and whose values are torsion over those of the subfield, has rank one.
-/

namespace SectionConjecture

open Polynomial

/-- In a rank-one valuation ring, an element with bounded powers is integral. -/
theorem mem_of_forall_mul_pow_mem {M : Type*} [Field M] {V : ValuationSubring M}
    (hV : IsCoatom V) {c x : M} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ (n + 1) ∈ V) : x ∈ V := by
  by_contra hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx V.zero_mem
  obtain ⟨u, huV, hux⟩ : ∃ u ∈ V, u * x = 1 :=
    ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hx, inv_mul_cancel₀ hx0⟩
  obtain ⟨d, hdc⟩ : ∃ d, d * c = 1 := ⟨c⁻¹, inv_mul_cancel₀ hc⟩
  let S : Subring M :=
    { carrier := {y | ∃ n : ℕ, u ^ n * y ∈ V}
      zero_mem' := ⟨0, by rw [mul_zero]; exact V.zero_mem⟩
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact V.one_mem⟩
      add_mem' := by
        rintro y z ⟨n, hn⟩ ⟨l, hl⟩
        refine ⟨n + l, ?_⟩
        rw [show u ^ (n + l) * (y + z) = u ^ l * (u ^ n * y) + u ^ n * (u ^ l * z) by ring]
        exact add_mem (mul_mem (pow_mem huV l) hn) (mul_mem (pow_mem huV n) hl)
      mul_mem' := by
        rintro y z ⟨n, hn⟩ ⟨l, hl⟩
        refine ⟨n + l, ?_⟩
        rw [show u ^ (n + l) * (y * z) = (u ^ n * y) * (u ^ l * z) by ring]
        exact mul_mem hn hl
      neg_mem' := by
        rintro y ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [mul_neg]
        exact neg_mem hn }
  have hVS : V.toSubring ≤ S := fun y hy ↦ ⟨0, by rw [pow_zero, one_mul]; exact hy⟩
  have hle : V ≤ V.ofLE S hVS := hVS
  have hxS : x ∈ V.ofLE S hVS :=
    show ∃ n : ℕ, u ^ n * x ∈ V from ⟨1, by rw [pow_one, hux]; exact V.one_mem⟩
  have hlt : V < V.ofLE S hVS := lt_of_le_of_ne hle fun he ↦ hx (by rw [he]; exact hxS)
  have hdS : d ∈ V.ofLE S hVS := by
    rw [hV.2 _ hlt]
    trivial
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u ^ n * d ∈ V := hdS
  have hxn : x = u ^ n * d * (c * x ^ (n + 1)) := by
    calc
      x = (u * x) ^ n * (d * c) * x := by rw [hux, hdc]; simp
      _ = u ^ n * d * (c * x ^ (n + 1)) := by ring
  exact hx (by rw [hxn]; exact mul_mem hn (h n))

/-- At rank one, the powers of a topologically nilpotent element
clear the denominator of any element. -/
theorem exists_mul_pow_mem_of_isCoatom {M : Type*} [Field M]
    {V : ValuationSubring M} (hV : IsCoatom V) {p : M} (hp : p⁻¹ ∉ V) (x : M) :
    ∃ n : ℕ, p ^ n * x ∈ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by rw [mul_zero]; exact V.zero_mem⟩
  have hn : ¬ ∀ n : ℕ, x⁻¹ * (p⁻¹) ^ (n + 1) ∈ V :=
    fun h ↦ hp (mem_of_forall_mul_pow_mem hV (inv_ne_zero hx) h)
  obtain ⟨n, hn⟩ := not_forall.mp hn
  refine ⟨n + 1, ?_⟩
  simpa only [mul_inv_rev, inv_pow, inv_inv] using (V.mem_or_inv_mem _).resolve_left hn

/-- A nonzero polynomial vanishing at `y ≠ 0` has two nonzero coefficients whose values differ
by a power of the value of `y`: the largest term of the sum is attained twice. -/
theorem exists_valuation_coeff_eq_mul_pow {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {q : L[X]} (hq : q ≠ 0) {y : L}
    (hy : y ≠ 0) (h : q.eval y = 0) :
    ∃ i j, i < j ∧ q.coeff i ≠ 0 ∧ q.coeff j ≠ 0 ∧
      v (q.coeff i) = v (q.coeff j) * v y ^ (j - i) := by
  classical
  set f : ℕ → L := fun i ↦ q.coeff i * y ^ i
  have hsum : ∑ i ∈ q.support, f i = 0 := by
    rw [← h, eval_eq_sum, sum_def]
  obtain ⟨i, hi, hmax⟩ :=
    q.support.exists_max_image (fun i ↦ v (f i)) (nonempty_support_iff.mpr hq)
  have hci := mem_support_iff.mp hi
  have hfi : f i ≠ 0 := mul_ne_zero hci (pow_ne_zero _ hy)
  have hadd := Finset.add_sum_erase q.support f hi
  have hne : (q.support.erase i).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty, add_zero, hsum] at hadd
    exact hfi hadd
  obtain ⟨j, hj, hjmax⟩ := (q.support.erase i).exists_max_image (fun i ↦ v (f i)) hne
  have heq : f i = -∑ l ∈ q.support.erase i, f l := by
    rw [eq_neg_iff_add_eq_zero, hadd, hsum]
  have hle : v (f i) ≤ v (f j) := by
    rw [heq, Valuation.map_neg]
    exact v.map_sum_le hjmax
  have hv : v (f i) = v (f j) := le_antisymm hle (hmax j (Finset.mem_of_mem_erase hj))
  have hcj := mem_support_iff.mp (Finset.mem_of_mem_erase hj)
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  simp only [f, map_mul, map_pow] at hv
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hji
  · refine ⟨j, i, hji, hcj, hci, mul_right_cancel₀ (pow_ne_zero j hy') ?_⟩
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hji.le]
    exact hv.symm
  · refine ⟨i, j, hji, hci, hcj, mul_right_cancel₀ (pow_ne_zero i hy') ?_⟩
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hji.le]
    exact hv

/-- A valuation subring agreeing on a subfield `K` with a rank-one valuation subring `W`, in which
an element of `K` is topologically nilpotent, has rank one once its values are torsion over
those of `K`. -/
theorem isCoatom_of_valuation_pow_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {W V : ValuationSubring L} (hW : IsCoatom W) {π : K} (hπ : (algebraMap K L π)⁻¹ ∉ W)
    (hKV : ∀ c : K, algebraMap K L c ∈ V ↔ algebraMap K L c ∈ W)
    (htor : ∀ y : L, y ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ c : K, c ≠ 0 ∧
      V.valuation (y ^ e) = V.valuation (algebraMap K L c)) :
    IsCoatom V := by
  have hπV : (algebraMap K L π)⁻¹ ∉ V := by
    rw [← map_inv₀, hKV, map_inv₀]
    exact hπ
  -- an element of value `|c|` with `c ∈ K` lies in any overring containing `π⁻¹`
  have hunit {y : L} {c : K} (hc : c ≠ 0)
      (hy : V.valuation y = V.valuation (algebraMap K L c)) : y / algebraMap K L c ∈ V := by
    have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    rw [← V.valuation_le_one_iff, map_div₀, hy, div_self ((Valuation.ne_zero_iff _).mpr hc')]
  refine ⟨fun h ↦ hπV (h ▸ ValuationSubring.mem_top _), fun Z hZ ↦ ?_⟩
  obtain ⟨x, hxZ, hxV⟩ := Set.exists_of_ssubset hZ
  have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
  obtain ⟨e, he, c, hc, hxc⟩ := htor x hx0
  have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hcZ : algebraMap K L c ∈ Z := by
    have hu := hunit hc hxc
    have hu' : (x ^ e / algebraMap K L c)⁻¹ ∈ V := by
      rw [← V.valuation_le_one_iff, map_inv₀, map_div₀, hxc,
        div_self ((Valuation.ne_zero_iff _).mpr hc'), inv_one]
    have : algebraMap K L c = x ^ e * (x ^ e / algebraMap K L c)⁻¹ := by
      rw [inv_div, mul_div_cancel₀ _ (pow_ne_zero e hx0)]
    rw [this]
    exact Z.mul_mem _ _ (Z.pow_mem hxZ e) (hZ.le hu')
  have hcW : algebraMap K L c ∉ W := by
    rw [← hKV, ← V.valuation_le_one_iff, ← hxc, map_pow, not_le]
    have h1 : 1 < V.valuation x := by
      rw [← not_le, V.valuation_le_one_iff]
      exact hxV
    exact one_lt_pow₀ h1 he.ne'
  obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isCoatom hW (p := (algebraMap K L c)⁻¹)
    (by rwa [inv_inv]) (algebraMap K L π)⁻¹
  have hπZ : (algebraMap K L π)⁻¹ ∈ Z := by
    have hmV : (algebraMap K L c)⁻¹ ^ m * (algebraMap K L π)⁻¹ ∈ V := by
      have := (hKV (c⁻¹ ^ m * π⁻¹)).mpr (by simpa only [map_mul, map_pow, map_inv₀] using hm)
      simpa only [map_mul, map_pow, map_inv₀] using this
    have : (algebraMap K L π)⁻¹ =
        algebraMap K L c ^ m * ((algebraMap K L c)⁻¹ ^ m * (algebraMap K L π)⁻¹) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc', one_pow, one_mul]
    rw [this]
    exact Z.mul_mem _ _ (Z.pow_mem hcZ m) (hZ.le hmV)
  refine eq_top_iff.mpr fun y _ ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · exact Z.zero_mem
  obtain ⟨d, hd, b, hb, hyb⟩ := htor y hy0
  have hb' : algebraMap K L b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isCoatom hW hπ (algebraMap K L b)
  have hnV : algebraMap K L π ^ n * algebraMap K L b ∈ V := by
    have := (hKV (π ^ n * b)).mpr (by simpa only [map_mul, map_pow] using hn)
    simpa only [map_mul, map_pow] using this
  have hπ0 : algebraMap K L π ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hπ
    exact hπ W.zero_mem
  have hyd : y ^ d ∈ Z := by
    have : y ^ d = y ^ d / algebraMap K L b * ((algebraMap K L π)⁻¹ ^ n *
        (algebraMap K L π ^ n * algebraMap K L b)) := by
      rw [← mul_assoc ((algebraMap K L π)⁻¹ ^ n), ← mul_pow, inv_mul_cancel₀ hπ0, one_pow,
        one_mul, div_mul_cancel₀ _ hb']
    rw [this]
    exact Z.mul_mem _ _ (hZ.le (hunit hb hyb))
      (Z.mul_mem _ _ (Z.pow_mem hπZ n) (hZ.le hnV))
  rcases Z.mem_or_inv_mem y with h | h
  · exact h
  have : y = y ^ d * y⁻¹ ^ (d - 1) := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.succ_sub_one, pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow,
      mul_one]
  rw [this]
  exact Z.mul_mem _ _ hyd (Z.pow_mem h _)

end SectionConjecture
