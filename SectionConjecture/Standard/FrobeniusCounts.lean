import SectionConjecture.Standard.PureFinite
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int

/-!
# Detecting positive p-rank by point counts

Draft §5, `splitglobal.tex` l.29–40. If the integral Frobenius trace is nonzero and the
residue characteristic exceeds `4g²`, the Weil bound makes the trace nonzero modulo `p`.
One of the roots then stays nonzero modulo a prime above `p`. Over a suitable finite
extension the point count is divisible by `p`.
-/

namespace SectionConjecture.Standard

/-- The trace is nonzero modulo `p` by the Weil bound and the auxiliary congruence
(draft §5, `splitglobal.tex` l.32–35). -/
theorem not_dvd_trace_of_weil_bound {g p l : ℕ} (hl : ¬ l ∣ 2 * g) (hp : 4 * g ^ 2 < p)
    {s : Multiset ℂ} (hcard : s.card = 2 * g) (hbound : ∀ z ∈ s, ‖z‖ ^ 2 ≤ (p : ℝ))
    {a : ℤ} (hs : s.sum = (a : ℂ)) (ha : a ≡ (2 * g : ℕ) [ZMOD l]) :
    ¬ (p : ℤ) ∣ a := by
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hl (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp ha.symm))
  have hp' : (2 * (g : ℝ)) ^ 2 < p := by
    rw [mul_pow]
    norm_num
    exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := lt_of_le_of_lt (sq_nonneg _) hp'
  have hnorm : |(a : ℝ)| < p := calc
    |(a : ℝ)| = ‖s.sum‖ := by rw [hs, Complex.norm_intCast]
    _ ≤ (s.map fun z ↦ ‖z‖).sum := norm_multiset_sum_le _
    _ ≤ (s.map fun _ ↦ Real.sqrt p).sum :=
      Multiset.sum_map_le_sum_map _ _ fun z hz ↦ Real.le_sqrt_of_sq_le (hbound z hz)
    _ = 2 * g * Real.sqrt p := by simp [hcard, nsmul_eq_mul]
    _ < Real.sqrt p * Real.sqrt p := mul_lt_mul_of_pos_right
      (Real.lt_sqrt_of_sq_lt hp') (Real.sqrt_pos.mpr hp₀)
    _ = p := Real.mul_self_sqrt hp₀.le
  intro hd
  apply ha₀
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at hnorm
  exact_mod_cast hnorm

/-- The arithmetic step in draft §5 (`splitglobal.tex`, lines 32–40).
If a multiset of algebraic integers has a sum prime to `p`, then some positive exponent `n`
makes the product of `1 - z ^ n` divisible by `p` whenever that product is a natural number. -/
theorem exists_dvd_of_sum_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {s : Multiset ℂ}
    (hi : ∀ z ∈ s, IsIntegral ℤ z) (hs : s.sum = (a : ℂ)) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ n : ℕ, 0 < n ∧ ∀ N : ℕ, (s.map (fun z ↦ 1 - z ^ n)).prod = (N : ℂ) → p ∣ N := by
  classical
  let A := integralClosure ℤ ℂ
  let c : A →+* ℂ := A.val.toRingHom
  let t : Multiset A := s.attach.map fun z ↦ ⟨z.val, hi z.val z.property⟩
  have ht : t.map c = s := by
    rw [Multiset.map_map]
    exact Multiset.attach_map_val s
  have hsum : t.sum = (a : A) := by
    apply Subtype.val_injective
    change c t.sum = c (a : A)
    rw [map_multiset_sum, ht, map_intCast, hs]
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) P
  let : Q.IsMaximal := hQ
  let : Q.LiesOver P := hQP
  let K := A ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let r : A →+* K := Ideal.Quotient.mk Q
  have hchar (b : ℤ) : (b : K) = 0 ↔ (p : ℤ) ∣ b := by
    rw [← map_intCast r, Ideal.Quotient.eq_zero_iff_mem]
    change algebraMap ℤ A b ∈ Q ↔ (p : ℤ) ∣ b
    rw [← Q.mem_of_liesOver P, Ideal.mem_span_singleton]
  let : CharP K p := ⟨fun b ↦ by
    rw [← Int.cast_natCast, hchar, Int.natCast_dvd_natCast]⟩
  have hsum' : (t.map r).sum ≠ 0 := by
    rw [← map_multiset_sum, hsum, map_intCast]
    exact (hchar a).not.mpr ha
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ t, r x ≠ 0 := by
    by_contra! h
    apply hsum'
    rw [Multiset.map_congr rfl h]
    simp
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hxint : IsIntegral (ZMod p) (r x) :=
    (Algebra.IsIntegral.isIntegral (R := ℤ) (r x)).tower_top
  let L := IntermediateField.adjoin (ZMod p) {r x}
  let : Module.Finite (ZMod p) L := IntermediateField.adjoin.finiteDimensional hxint
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  let y : L := ⟨r x, IntermediateField.mem_adjoin_simple_self (ZMod p) (r x)⟩
  have hy : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  let n := Fintype.card L - 1
  have hn : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hpow : r x ^ n = 1 :=
    congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
  refine ⟨n, hn, fun N hN ↦ ?_⟩
  have hprod : (t.map (fun z ↦ 1 - z ^ n)).prod = (N : A) := by
    apply Subtype.val_injective
    change c ((t.map (fun z ↦ 1 - z ^ n)).prod) = c (N : A)
    rw [map_multiset_prod, map_natCast, ← hN]
    have hmap : (t.map (fun z ↦ 1 - z ^ n)).map c =
        (t.map c).map (fun z ↦ 1 - z ^ n) := by
      simp [Multiset.map_map]
    rw [hmap, ht]
  apply (CharP.cast_eq_zero_iff K p N).mp
  rw [← map_natCast r, ← hprod, map_multiset_prod]
  apply Multiset.prod_eq_zero
  rw [Multiset.map_map, Multiset.mem_map]
  exact ⟨x, hx, by simp [hpow]⟩

open AlgebraicGeometry Polynomial OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {G : AGp (Sp k)}

private theorem neg_prod_geometric (r : FFPoly.Result G) :
    (((FFPoly.poly G).aroots ℂ).map Neg.neg).prod =
      algebraMap ℚ ℂ ((FFPoly.poly G).eval 0) := by
  let Q := (FFPoly.poly G).map (algebraMap ℚ ℂ)
  have he := (IsAlgClosed.splits Q).eval_eq_prod_roots_of_monic (r.monic.map _) (0 : ℂ)
  rw [← eval_zero_map]
  simpa only [Q, aroots_def, zero_sub] using he.symm

private theorem arithmetic_factorization (r : FFPoly.Result G) :
    (FFPoly.arithPoly G).map (algebraMap ℚ ℂ) =
      (((FFPoly.poly G).aroots ℂ).map fun z ↦ X - C z⁻¹).prod := by
  let s := (FFPoly.poly G).aroots ℂ
  have hc : algebraMap ℚ ℂ ((FFPoly.poly G).eval 0) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr r.byCounts.const
  have hn : ∀ z ∈ s, z ≠ 0 := by
    rintro z hz rfl
    apply hc
    rw [← neg_prod_geometric r]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨0, hz, neg_zero⟩)
  have hs : s.map (fun z ↦ (1 : ℂ[X]) - C z * X) =
      s.map (fun z ↦ C (-z) * (X - C z⁻¹)) := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hn z hz), map_neg, map_neg, map_one]
    ring
  have hC : (s.map fun z ↦ C (-z)).prod = C (algebraMap ℚ ℂ ((FFPoly.poly G).eval 0)) := by
    rw [← neg_prod_geometric r, map_multiset_prod, Multiset.map_map]
    rfl
  rw [FFPoly.arithPoly, Polynomial.map_mul, map_C, r.factor, hs, Multiset.prod_map_mul, hC,
    ← mul_assoc, ← C_mul, map_inv₀, inv_mul_cancel₀ hc, map_one, one_mul]

/-- Arithmetic Frobenius has as eigenvalues the inverses of the roots of the normalized
geometric polynomial used for point counts (draft §5, `splitglobal.tex` l.32–40). -/
theorem arithmetic_aroots (r : FFPoly.Result G) :
    (FFPoly.arithPoly G).aroots ℂ = ((FFPoly.poly G).aroots ℂ).map Inv.inv := by
  rw [aroots_def, arithmetic_factorization r]
  symm
  simpa only [Multiset.map_map, Function.comp_apply] using
    (roots_multiset_prod_X_sub_C (((FFPoly.poly G).aroots ℂ).map Inv.inv)).symm

/-- The characteristic polynomial of arithmetic Frobenius is monic. -/
theorem arithmetic_monic (r : FFPoly.Result G) : (FFPoly.arithPoly G).Monic := by
  apply (monic_map_iff (f := algebraMap ℚ ℂ)).mp
  rw [arithmetic_factorization r]
  exact monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The arithmetic Frobenius trace is the sum of the arithmetic roots. -/
theorem arithmetic_sum (r : FFPoly.Result G) :
    ((FFPoly.arithPoly G).aroots ℂ).sum = algebraMap ℚ ℂ (-(FFPoly.arithPoly G).nextCoeff) := by
  have hm := (arithmetic_monic r).map (algebraMap ℚ ℂ)
  rw [map_neg, ← nextCoeff_map_eq, (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic hm,
    neg_neg]

variable [Finite k]

/-- The Weil bound in the arithmetic Frobenius convention. -/
theorem norm_sq_arithmetic_root (r : FFPoly.Result G) (hG : G.AbVar) :
    ∀ z ∈ (FFPoly.arithPoly G).aroots ℂ, ‖z‖ ^ 2 = (Nat.card k : ℝ) := by
  obtain ⟨P, _, hP, hnorm⟩ := purePoly_of_result r hG
  have he : P = FFPoly.poly G := by simpa using hP
  subst P
  rw [arithmetic_aroots r]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_inv, inv_pow, hnorm x (mem_aroots.mp hx).2, zpow_neg, zpow_one, inv_inv]

/-- The arithmetic Frobenius determinant formula for the number of rational points over
each finite extension (draft §5, `splitglobal.tex` l.37–40). -/
theorem prod_one_sub_arithmetic_pow (r : FFPoly.Result G) (hG : G.AbVar)
    {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) {L : Type} [Field L] [Finite L]
    (i : k →+* L) (n : ℕ) (hL : Nat.card L = Nat.card k ^ n) :
    (((FFPoly.arithPoly G).aroots ℂ).map (fun z ↦ 1 - z ^ n)).prod =
      (Nat.card (G.pt (Sp.pt i)) : ℂ) := by
  let s := (FFPoly.poly G).aroots ℂ
  have hcard : s.card = 2 * d := (FFPoly.card_roots G).trans (r.natDegree hG hd)
  have heven : (-1 : ℂ) ^ s.card = 1 := by rw [hcard, pow_mul]; simp
  have hprod : s.prod = ((Nat.card k : ℂ) ^ d)⁻¹ := by
    have h := neg_prod_geometric r
    rw [Multiset.prod_map_neg, heven, one_mul, r.eval_zero hG hd, map_inv₀, _root_.map_pow,
      map_natCast] at h
    exact h
  have hn : ∀ z ∈ s, z ≠ 0 := by
    rintro z hz rfl
    have h := Multiset.prod_eq_zero hz
    rw [hprod] at h
    have : 0 < Nat.card k := Nat.card_pos
    exact inv_ne_zero (pow_ne_zero d (Nat.cast_ne_zero.mpr this.ne')) h
  have hprod' : (s.map (fun z ↦ z ^ n)).prod = ((Nat.card L : ℂ) ^ d)⁻¹ := by
    rw [show (fun z : ℂ ↦ z ^ n) = (fun z ↦ id z ^ n) from rfl, Multiset.prod_map_pow,
      Multiset.map_id, hprod, inv_pow, hL, Nat.cast_pow, pow_right_comm]
  have hmul : s.map (fun z ↦ (1 - z⁻¹ ^ n) * z ^ n) =
      (s.map (fun z ↦ 1 - z ^ n)).map Neg.neg := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    rw [Function.comp_apply, sub_mul, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (hn z hz))]
    ring
  have h := congrArg Multiset.prod hmul
  rw [Multiset.prod_map_mul, hprod', Multiset.prod_map_neg, Multiset.card_map, heven, one_mul,
    r.byCounts.count hd i n hL, div_eq_mul_inv] at h
  rw [arithmetic_aroots r, Multiset.map_map]
  have : 0 < Nat.card L := Nat.card_pos
  exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero d (Nat.cast_ne_zero.mpr this.ne'))) h

end SectionConjecture.Standard
