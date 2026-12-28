import SectionConjecture.Phase2.DecompositionDensity
import SectionConjecture.Phase2.NodeAnnulusPatching

/-!
# Horizontal orders on a Kummer branch

For the divisor correction in §5 of *The p-adic section conjecture* (6 October 2026),
`prop:arbitrary-roots`, we need two facts about rational functions. At a nonzero
sheet of the cover, approximating the Kummer coordinate to successive orders
shows that `t - β` is a local parameter. The coefficients of a polynomial over
`K(t)` for the function bound the set of fibres where a correction is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- A nonzero constant is a unit at a horizontal valuation. -/
theorem valuation_const_of_mem {V : ValuationSubring L}
    (hc : ∀ c : K, algebraMap K L c ∈ V)
    {c : K} (h : c ≠ 0) : V.valuation (algebraMap K L c) = 1 :=
  let j : K →+* V := (algebraMap K L).codRestrict V.toSubring hc
  (V.valuation_eq_one_iff (j c)).mp ((isUnit_iff_ne_zero.mpr h).map j)

private theorem val_pow_sub_le {V : ValuationSubring L} {a b : L}
    (ha : V.valuation a ≤ 1) (hb : V.valuation b ≤ 1) (m : ℕ) :
    V.valuation (a ^ m - b ^ m) ≤ V.valuation (a - b) := by
  cases m with
  | zero => simp
  | succ m =>
    simpa using NodeAnnulus.valuation_pow_sub_pow_le ha hb le_rfl (Nat.succ_pos m)

private theorem val_mul_sub_mul_le {V : ValuationSubring L} {a b c d : L}
    {B : V.ValueGroup} (hb : V.valuation b ≤ 1) (hc : V.valuation c ≤ 1)
    (hac : V.valuation (a - c) ≤ B) (hbd : V.valuation (b - d) ≤ B) :
    V.valuation (a * b - c * d) ≤ B := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  apply V.valuation.map_add_le
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hb).trans hac
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hc).trans hbd

private theorem val_eval₂_sub_le {R : Type} [CommRing R] {V : ValuationSubring L}
    (f : R →+* L) (P : R[X]) {a b : L} (ha : V.valuation a ≤ 1) (hb : V.valuation b ≤ 1)
    {B : V.ValueGroup} (hB : ∀ n ∈ P.support, V.valuation (f (P.coeff n)) ≤ B) :
    V.valuation (P.eval₂ f a - P.eval₂ f b) ≤ B * V.valuation (a - b) := by
  simp only [eval₂_eq_sum, Polynomial.sum, ← Finset.sum_sub_distrib]
  apply V.valuation.map_sum_le
  intro n hn
  rw [← mul_sub, map_mul]
  exact mul_le_mul' (hB n hn) (val_pow_sub_le ha hb n)

private theorem val_le_one_of_sub_le {V : ValuationSubring L} {a b : L}
    (h : V.valuation (a - b) ≤ 1) (hb : V.valuation b ≤ 1) : V.valuation a ≤ 1 := by
  rw [← sub_add_cancel a b]
  exact V.valuation.map_add_le h hb

private theorem polynomial_order {t : L} {β : K} (V : ValuationSubring L)
    (hK : ∀ c : K, algebraMap K L c ∈ V) (htV : V.valuation (t - algebraMap K L β) < 1)
    (p : K[X]) (hp : p ≠ 0) :
    V.valuation (aeval t p) = V.valuation (t - algebraMap K L β) ^ p.rootMultiplicity β := by
  obtain ⟨q, hq, hnot⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp β
  have hb : V.valuation (algebraMap K L β) ≤ 1 := (V.valuation_le_one_iff _).mpr (hK β)
  have hclose := val_eval₂_sub_le (V := V) (algebraMap K L) q
    (val_le_one_of_sub_le htV.le hb) hb (B := 1)
    (fun n _ => (V.valuation_le_one_iff _).mpr (hK (q.coeff n)))
  rw [eval₂_at_apply, one_mul] at hclose
  have hconst : V.valuation (algebraMap K L (q.eval β)) = 1 :=
    valuation_const_of_mem hK (fun h => hnot (dvd_iff_isRoot.mpr h))
  have hqv : V.valuation (aeval t q) = 1 := by
    rw [← hconst]
    exact V.valuation.map_eq_of_sub_lt (hclose.trans_lt (hconst.symm ▸ htV))
  calc
    _ = V.valuation (aeval t ((X - C β) ^ p.rootMultiplicity β * q)) :=
      congrArg (fun r : K[X] => V.valuation (aeval t r)) hq
    _ = _ := by simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, hqv, mul_one]

private theorem parameter_ne_zero {t : L} (ht : Transcendental K t) (β : K) :
    t - algebraMap K L β ≠ 0 := by
  simpa only [map_sub, aeval_X, aeval_C, map_zero] using
    (transcendental_iff_injective.mp ht).ne (X_sub_C_ne_zero β)

private theorem rational_order {t : L} {β : K} (ht : Transcendental K t) {y : L}
    (hy : y ∈ K⟮t⟯) (hy0 : y ≠ 0) :
    ∃ n : ℤ, ∀ V : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ V) →
      V.valuation (t - algebraMap K L β) < 1 →
      V.valuation y = V.valuation (t - algebraMap K L β) ^ n := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hy
  have hp : p ≠ 0 := by rintro rfl; simp at hy0
  have hq : q ≠ 0 := by rintro rfl; simp at hy0
  refine ⟨(p.rootMultiplicity β : ℤ) - q.rootMultiplicity β, fun V hK hV => ?_⟩
  rw [map_div₀, polynomial_order V hK hV p hp, polynomial_order V hK hV q hq,
    zpow_natCast_sub_natCast₀ (V.valuation.ne_zero_iff.mpr (parameter_ne_zero ht β))]

private structure AtKummerBranch (V : ValuationSubring L) (t z : L) (β ζ : K) : Prop where
  rank : IsCoatom V
  const_mem : ∀ c : K, algebraMap K L c ∈ V
  t_near : V.valuation (t - algebraMap K L β) < 1
  z_near : V.valuation (z - algebraMap K L ζ) < 1

private theorem branch_approximation [CharZero K] {t z : L} {β ζ : K} {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hζ : ζ ≠ 0) (hz : z ^ ℓ ∈ K⟮t⟯) (n : ℕ) :
    ∃ w ∈ K⟮t⟯, ∀ V : ValuationSubring L, AtKummerBranch V t z β ζ →
      V.valuation (z - w) ≤ V.valuation (z - algebraMap K L ζ) ^ (n + 1) := by
  let c := algebraMap K L ζ
  let d := algebraMap K L ((ℓ : K) * ζ ^ (ℓ - 1))
  have hdK : (ℓ : K) * ζ ^ (ℓ - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne') (pow_ne_zero _ hζ)
  have hd : d = (ℓ : L) * c ^ (ℓ - 1) := by simp [d, c]
  induction n with
  | zero =>
    exact ⟨c, IntermediateField.algebraMap_mem _ _, fun V _ => by simp [c]⟩
  | succ n ih =>
    obtain ⟨w, hw, hApprox⟩ := ih
    let w' := w + (z ^ ℓ - w ^ ℓ) / d
    refine ⟨w', add_mem hw (div_mem (sub_mem hz (pow_mem hw _))
      (IntermediateField.algebraMap_mem _ _)), fun V hV => ?_⟩
    let r := V.valuation (z - c)
    have hr : r < 1 := hV.z_near
    have hc : V.valuation c = 1 := valuation_const_of_mem hV.const_mem hζ
    have hdV : V.valuation d = 1 := valuation_const_of_mem hV.const_mem hdK
    have hErr : V.valuation (z - w) ≤ r ^ (n + 1) := hApprox V hV
    have hwc : V.valuation (w - c) ≤ r := by
      rw [show w - c = (w - z) + (z - c) by ring]
      apply V.valuation.map_add_le _ le_rfl
      rw [V.valuation.map_sub_swap w z]
      refine hErr.trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hr.le)
    have hzV : V.valuation z ≤ 1 := val_le_one_of_sub_le hr.le hc.le
    have hwV : V.valuation w ≤ 1 := val_le_one_of_sub_le (hwc.trans hr.le) hc.le
    let S := ∑ i ∈ Finset.range ℓ, z ^ i * w ^ (ℓ - 1 - i)
    have hS : V.valuation (d - S) ≤ r := by
      rw [hd, ← geom_sum₂_self c ℓ]
      dsimp [S]
      rw [← Finset.sum_sub_distrib]
      refine V.valuation.map_sum_le fun i _ => val_mul_sub_mul_le ?_ ?_ ?_ ?_
      · rw [map_pow]; exact pow_le_one₀ zero_le hc.le
      · rw [map_pow]; exact pow_le_one₀ zero_le hzV
      · exact (val_pow_sub_le hc.le hzV i).trans (le_of_eq (V.valuation.map_sub_swap c z))
      · exact (val_pow_sub_le hc.le hwV _).trans ((V.valuation.map_sub_swap c w).le.trans hwc)
    have he : z - w' = (z - w) * (d - S) / d := by
      have hd0 : d ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hdK
      dsimp [w']
      rw [← show S * (z - w) = z ^ ℓ - w ^ ℓ from geom_sum₂_mul z w ℓ]
      field_simp
      ring
    rw [he, map_div₀, map_mul, hdV, div_one, pow_succ]
    exact mul_le_mul' hErr hS

private theorem branch_order_of_aeval [CharZero K] {t z : L} {β ζ : K} {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hζ : ζ ≠ 0) (ht : Transcendental K t) (hz : z ^ ℓ ∈ K⟮t⟯)
    (P : K⟮t⟯[X]) (hP : aeval z P ≠ 0) :
    ∃ m : ℤ, ∀ V : ValuationSubring L, AtKummerBranch V t z β ζ →
      V.valuation (aeval z P) = V.valuation (t - algebraMap K L β) ^ m := by
  classical
  choose w hw hApprox using fun n => branch_approximation (β := β) hℓ hζ hz n
  let y (n : ℕ) : L := aeval (w n) P
  have hy (n : ℕ) : y n ∈ K⟮t⟯ := by
    let wn : K⟮t⟯ := ⟨w n, hw n⟩
    change (aeval ((Algebra.ofId K⟮t⟯ L) wn) P) ∈ K⟮t⟯
    rw [aeval_algHom_apply]
    exact (aeval wn P).property
  have hStable (V : ValuationSubring L) (hV : AtKummerBranch V t z β ζ) :
      ∃ N : ℕ, ∀ n ≥ N, V.valuation (y n) = V.valuation (aeval z P) := by
    let B : V.ValueGroup :=
      max 1 (P.support.sup fun i => V.valuation (algebraMap K⟮t⟯ L (P.coeff i)))
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    let r := V.valuation (z - algebraMap K L ζ)
    obtain ⟨u, hu⟩ := V.valuation_surjective (V.valuation (aeval z P) / B)
    have hu0 : u ≠ 0 := V.valuation.ne_zero_iff.mp (by
      rw [hu]; exact div_ne_zero (V.valuation.ne_zero_iff.mpr hP) hB.ne')
    obtain ⟨N, hN⟩ := exists_pow_lt_valuation_of_isCoatom hV.rank hV.z_near hu0
    refine ⟨N, fun n hn => V.valuation.map_eq_of_sub_lt ?_⟩
    rw [V.valuation.map_sub_swap]
    have hzV : V.valuation z ≤ 1 := val_le_one_of_sub_le hV.z_near.le
      ((V.valuation_le_one_iff _).mpr (hV.const_mem ζ))
    have hwV : V.valuation (w n) ≤ 1 := by
      apply val_le_one_of_sub_le _ hzV
      rw [V.valuation.map_sub_swap]
      exact (hApprox n V hV).trans (pow_le_one₀ zero_le hV.z_near.le)
    calc
      _ ≤ B * V.valuation (z - w n) :=
        val_eval₂_sub_le (algebraMap K⟮t⟯ L) P hzV hwV fun i hi =>
          (Finset.le_sup (f := fun j => V.valuation (algebraMap K⟮t⟯ L (P.coeff j))) hi).trans
            (le_max_right _ _)
      _ ≤ B * r ^ (n + 1) := mul_le_mul' le_rfl (hApprox n V hV)
      _ ≤ B * r ^ N :=
        mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hV.z_near.le (Nat.le_succ_of_le hn))
      _ < _ := (lt_div_iff₀' hB).mp (hN.trans_eq hu)
  by_cases h : ∃ V : ValuationSubring L, AtKummerBranch V t z β ζ
  · obtain ⟨W, hW⟩ := h
    obtain ⟨N, hN⟩ := hStable W hW
    have hy0 (n : ℕ) (hn : N ≤ n) : y n ≠ 0 :=
      W.valuation.ne_zero_iff.mp ((hN n hn).trans_ne (W.valuation.ne_zero_iff.mpr hP))
    obtain ⟨m, hm⟩ := rational_order (β := β) ht (hy N) (hy0 N le_rfl)
    refine ⟨m, fun V hV => ?_⟩
    obtain ⟨M, hM⟩ := hStable V hV
    let j := max N M
    have hNj : N ≤ j := le_max_left _ _
    obtain ⟨m', hm'⟩ := rational_order (β := β) ht (hy j) (hy0 j hNj)
    have hmEq : m' = m := zpow_right_injective₀
      (W.valuation.pos_iff.mpr (parameter_ne_zero ht β)) hW.t_near.ne <|
        (hm' W hW.const_mem hW.t_near).symm.trans
          ((hN j hNj).trans ((hN N le_rfl).symm.trans (hm W hW.const_mem hW.t_near)))
    rw [← hM j (le_max_right _ _), hm' V hV.const_mem hV.t_near, hmEq]
  · exact ⟨0, fun V hV => (h ⟨V, hV⟩).elim⟩

/-- The order on a Kummer branch with nonzero specified residue is an integer multiple of
that of `t - β`, uniformly for the horizontal valuations at that branch. This is the local
parameter calculation for §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*. -/
theorem exists_branch_order [CharZero K] {t z : L} {β ζ : K} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hζ : ζ ≠ 0) (ht : Transcendental K t) (hz : z ^ ℓ ∈ K⟮t⟯)
    {x : L} (hx : x ∈ K⟮t⟯⟮z⟯) (hx0 : x ≠ 0) :
    ∃ n : ℤ, ∀ V : ValuationSubring L, IsCoatom V → (∀ c : K, algebraMap K L c ∈ V) →
      V.valuation (t - algebraMap K L β) < 1 → V.valuation (z - algebraMap K L ζ) < 1 →
      V.valuation x = V.valuation (t - algebraMap K L β) ^ n := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K⟮t⟯ x).mp hx
  have hP : aeval z P ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hQ : aeval z Q ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  obtain ⟨m, hm⟩ := branch_order_of_aeval (β := β) hℓ hζ ht hz P hP
  obtain ⟨n, hn⟩ := branch_order_of_aeval (β := β) hℓ hζ ht hz Q hQ
  refine ⟨m - n, fun V hr hK htV hzV => ?_⟩
  have h : AtKummerBranch V t z β ζ := ⟨hr, hK, htV, hzV⟩
  rw [map_div₀, hm V h, hn V h, zpow_sub₀ (V.valuation.ne_zero_iff.mpr (parameter_ne_zero ht β))]

private theorem exists_finite_bad_fibres_coeff {t : L} (a : K⟮t⟯) :
    ∃ S : Finset K, ∀ (β : K), β ∉ S → ∀ V : ValuationSubring L,
      (∀ c : K, algebraMap K L c ∈ V) → V.valuation (t - algebraMap K L β) < 1 →
      a ≠ 0 → V.valuation (a : L) = 1 := by
  classical
  obtain ⟨p, q, ha⟩ := (IntermediateField.mem_adjoin_simple_iff K (a : L)).mp a.property
  refine ⟨p.roots.toFinset ∪ q.roots.toFinset, fun β hβ V hK ht ha0 => ?_⟩
  have ha0' : (a : L) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact ha0' (by simp [ha])
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact ha0' (by simp [ha])
  have hp : p.eval β ≠ 0 := fun h => hβ (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((p.mem_roots hp0).mpr h)))
  have hq : q.eval β ≠ 0 := fun h => hβ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((q.mem_roots hq0).mpr h)))
  rw [ha, map_div₀, polynomial_order V hK ht p hp0, polynomial_order V hK ht q hq0,
    rootMultiplicity_eq_zero hp, rootMultiplicity_eq_zero hq, pow_zero, div_one]

/-- A nonzero algebraic function has no zeros or poles above all but finitely many
finite base points. This is the finiteness of the fibres to correct in §5 of
*The p-adic section conjecture* (6 October 2026), proof of `prop:arbitrary-roots`.
Away from the zeros and poles of the nonzero coefficients of a polynomial for `x`,
a nonzero root has unit value at every prolongation. -/
theorem exists_finite_bad_fibres {t x : L}
    (hx : IsAlgebraic K⟮t⟯ x) (hx0 : x ≠ 0) :
    ∃ S : Finset K, ∀ (β : K), β ∉ S → ∀ V : ValuationSubring L,
      (∀ c : K, algebraMap K L c ∈ V) → V.valuation (t - algebraMap K L β) < 1 →
      V.valuation x = 1 := by
  classical
  obtain ⟨q, hq, hqx⟩ := hx
  let Q := q.map (algebraMap K⟮t⟯ L)
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K⟮t⟯ L).injective).mpr hq
  have hQx : Q.eval x = 0 := by
    rwa [show Q = q.map (algebraMap K⟮t⟯ L) from rfl, eval_map_algebraMap]
  choose S hS using fun n => exists_finite_bad_fibres_coeff (q.coeff n)
  refine ⟨q.support.biUnion S, fun β hβ V hK ht => ?_⟩
  obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow V.valuation hQ hx0 hQx
  have hcoeff (n : ℕ) (hn : Q.coeff n ≠ 0) : V.valuation (Q.coeff n) = 1 := by
    rw [show Q = q.map (algebraMap K⟮t⟯ L) from rfl, coeff_map] at hn ⊢
    have hn' : q.coeff n ≠ 0 := fun e => hn (by rw [e, map_zero])
    exact hS n β (fun h => hβ (Finset.mem_biUnion.mpr ⟨n, mem_support_iff.mpr hn', h⟩))
      V hK ht hn'
  rw [hcoeff i hi, hcoeff j hj, one_mul] at hv
  exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_pos_of_lt hij).ne').mp hv.symm

end SectionConjecture.Phase2
