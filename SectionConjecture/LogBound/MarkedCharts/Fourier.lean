import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Recovering mixed coefficients from finitely many directions

For §20.1, equation (20.1), a polynomial in the directions of a line chart
can be tested on a product of roots of unity. The same order works for
every polynomial of the given degree at one place. At an infinite place
the grid size cancels the cost of summation. At a finite place we choose
the order to be a unit and use the ultrametric inequality.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open scoped BigOperators

variable {ι K : Type*} [Field K] {m : ℕ}

/-- The point indexed by `j` in the product grid of powers of `ζ`. -/
def gridPoint (ζ : K) (j : ι → Fin m) (i : ι) : K :=
  ζ ^ (j i).val

/-- The inverse of the monomial of exponent `a` at the grid point indexed by `j`. -/
def weight [Fintype ι] (ζ : K) (j : ι → Fin m) (a : ι →₀ ℕ) : K :=
  ∏ i, (gridPoint ζ j i) ^ (-(a i : ℤ))

private theorem sum_coordinate {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    ∑ j : Fin m, (ζ ^ j.val) ^ (-(a : ℤ)) * (ζ ^ j.val) ^ b = 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  let q := ζ ^ b / ζ ^ a
  have hq : q ^ m = 1 := by
    simp only [q, div_pow, pow_right_comm ζ b m, pow_right_comm ζ a m, hζ.pow_eq_one,
      one_pow, div_one]
  have hq' : q ≠ 1 := by
    intro h
    have e := (div_eq_one_iff_eq (pow_ne_zero a (hζ.ne_zero hm.ne'))).mp h
    exact hab (hζ.pow_inj ha hb e.symm)
  let χ := AddChar.zmodChar m hq
  have hχ : χ ≠ 1 := by
    apply AddChar.ne_one_iff.mpr
    refine ⟨((1 : ℕ) : ZMod m), ?_⟩
    simpa only [χ, AddChar.zmodChar_apply', pow_one] using hq'
  have val_finEquiv (j : Fin m) : (ZMod.finEquiv m j).val = j.val := by
    cases m with
    | zero => exact Fin.elim0 j
    | succ m => rfl
  calc
    _ = ∑ x : ZMod m, χ x := by
      refine Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun j => ?_
      change _ = χ (ZMod.finEquiv m j)
      rw [show χ (ZMod.finEquiv m j) = q ^ j.val by
        rw [AddChar.zmodChar_apply, val_finEquiv]]
      rw [zpow_neg, zpow_natCast, pow_right_comm ζ j.val a, pow_right_comm ζ j.val b]
      simp only [q, div_pow]
      exact (div_eq_inv_mul _ _).symm
    _ = 0 := AddChar.sum_eq_zero_of_ne_one hχ

open scoped Classical in
/-- Finite Fourier inversion on the product grid extracts the coefficient of `a`
when all exponents lie below the order of the primitive root. -/
theorem inversion [Fintype ι] {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (P : MvPolynomial ι K) (hp : ∀ b ∈ P.support, ∀ i, b i < m)
    (a : ι →₀ ℕ) (ha : ∀ i, a i < m) :
    (∑ j : ι → Fin m, weight ζ j a * MvPolynomial.eval (gridPoint ζ j) P) =
      (Fintype.card (ι → Fin m) : K) * P.coeff a := by
  classical
  let kernel (b : ι →₀ ℕ) (j : ι → Fin m) : K :=
    ∏ i, (gridPoint ζ j i) ^ (-(a i : ℤ)) * (gridPoint ζ j i) ^ (b i)
  have horth (b : ι →₀ ℕ) (hb : b ∈ P.support) (hne : b ≠ a) :
      ∑ j, kernel b j = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hne (Finsupp.ext fun i => (h i).symm)
    dsimp only [kernel, gridPoint]
    rw [← Fintype.prod_sum
      (fun i (j : Fin m) => (ζ ^ j.val) ^ (-(a i : ℤ)) * (ζ ^ j.val) ^ (b i))]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (sum_coordinate hζ hm (ha i) (hp b hb i) hi)
  have hdiag (j : ι → Fin m) : kernel a j = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero hm.ne')))
  calc
    _ = ∑ j : ι → Fin m, ∑ b ∈ P.support, kernel b j * P.coeff b := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.eval_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [kernel, weight]
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ = ∑ b ∈ P.support, (∑ j, kernel b j) * P.coeff b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = (∑ j, kernel a j) * P.coeff a := by
      refine Finset.sum_eq_single a ?_ ?_
      · intro b hb hne
        rw [horth b hb hne, zero_mul]
      · intro h
        have hz : MvPolynomial.coeff a P = 0 := MvPolynomial.notMem_support_iff.mp h
        rw [hz, mul_zero]
    _ = _ := by simp [hdiag]

open OAI.NumberTheory.Transcendence Arith MvPolynomial

/-- At a finite place, one of two consecutive orders is a unit. -/
theorem exists_grid_order (v : Emb K) (k : ℕ) :
    ∃ m : ℕ, (m = k + 1 ∨ m = k + 2) ∧ (v.base ≠ none → v.abv (m : K) = 1) := by
  by_cases hv : v.base = none
  · exact ⟨k + 1, Or.inl rfl, fun h => (h hv).elim⟩
  have up (n : ℕ) : v.abv (n : K) ≤ 1 :=
    (v.isNonarchimedean hv).apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv)
  have h := v.isNonarchimedean hv ((k + 2 : ℕ) : K) (-((k + 1 : ℕ) : K))
  rw [AbsoluteValue.map_neg, ← sub_eq_add_neg, Nat.cast_succ, add_sub_cancel_left,
    map_one, ← Nat.cast_succ, le_max_iff] at h
  rcases h with h | h
  · exact ⟨k + 2, Or.inr rfl, fun _ => le_antisymm (up _) h⟩
  · exact ⟨k + 1, Or.inl rfl, fun _ => le_antisymm (up _) h⟩

variable [Fintype ι]

/-- A common bound on all grid evaluations bounds every coefficient, without
a loss depending on the order or the number of variables. -/
theorem coefficient_bound_of_grid (v : Emb K) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (hm : 0 < m) (hu : v.base ≠ none → v.abv (m : K) = 1)
    (P : MvPolynomial ι K) (hp : ∀ b ∈ P.support, ∀ i, b i < m)
    {C : ℝ} (h : ∀ j : ι → Fin m, v.abv (eval (gridPoint ζ j) P) ≤ C)
    (a : ι →₀ ℕ) : v.abv (P.coeff a) ≤ C := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  by_cases ha : a ∈ P.support
  · have hroot : v.abv ζ = 1 := by
      apply (pow_left_inj₀ (v.abv.nonneg _) zero_le_one hm.ne').mp
      rw [← map_pow, hζ.pow_eq_one, map_one, one_pow]
    have hterm (j : ι → Fin m) (_ : j ∈ Finset.univ) :
        v.abv (weight ζ j a * eval (gridPoint ζ j) P) ≤ C := by
      simpa only [map_mul, weight, gridPoint, map_prod, map_zpow₀, map_pow, hroot,
        one_pow, one_zpow, Finset.prod_const_one, one_mul] using h j
    have e := congrArg v.abv (inversion hζ hm P hp a (hp a ha))
    rw [map_mul] at e
    by_cases hv : v.base = none
    · have hcard (n : ℕ) : v.abv (n : K) = (n : ℝ) := by
        simpa using v.abv_intCast_of_base hv n
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
        (Fintype.card_pos (α := ι → Fin m)) : (0 : ℝ) < _)
      rw [hcard] at e
      rw [← e]
      refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
      rw [nsmul_eq_mul, Finset.card_univ]
    · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, map_pow, hu hv, one_pow, one_mul] at e
      rw [← e]
      exact ((v.isNonarchimedean hv).apply_sum_le_sup Finset.univ_nonempty).trans
        (Finset.sup'_le _ _ hterm)
  · have hz : coeff a P = 0 := notMem_support_iff.mp ha
    rw [hz, map_zero]
    exact (v.abv.nonneg _).trans (h fun _ => 0)

/-- For equation (20.1), one order, chosen before the polynomial, suffices.
At a maximizing point of the corresponding grid of roots of unity the
absolute value dominates every coefficient simultaneously. -/
theorem coefficient_bound (v : Emb qbar) (k : ℕ) :
    ∃ m : ℕ, (m = k + 1 ∨ m = k + 2) ∧ (v.base ≠ none → v.abv (m : qbar) = 1) ∧
      ∀ P : MvPolynomial ι qbar, (∀ a ∈ P.support, ∀ i, a i ≤ k) →
        ∃ x : ι → qbar, (∀ i, x i ^ m = 1) ∧
          (∀ y : ι → qbar, (∀ i, y i ^ m = 1) → v.abv (eval y P) ≤ v.abv (eval x P)) ∧
          ∀ a, v.abv (P.coeff a) ≤ v.abv (eval x P) := by
  classical
  obtain ⟨m, hm, hu⟩ := exists_grid_order v k
  have hk : k < m := by omega
  have hm' : 0 < m := Nat.zero_lt_of_lt hk
  let : NeZero m := ⟨hm'.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar m
  refine ⟨m, hm, hu, fun P hp => ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image
    (fun j : ι → Fin m => v.abv (eval (gridPoint ζ j) P)) Finset.univ_nonempty
  refine ⟨gridPoint ζ j, fun i => ?_, fun y hy => ?_, ?_⟩
  · rw [gridPoint, pow_right_comm, hζ.pow_eq_one, one_pow]
  · choose n hn he using fun i => hζ.eq_pow_of_pow_eq_one (hy i)
    have h : y = gridPoint ζ (fun i => (⟨n i, hn i⟩ : Fin m)) :=
      funext fun i => (he i).symm
    rw [h]
    exact hj _ (Finset.mem_univ _)
  · exact coefficient_bound_of_grid v hζ hm' hu P
      (fun a ha i => (hp a ha i).trans_lt hk) (fun j => hj j (Finset.mem_univ j))

end

end SectionConjecture.LogBound.MarkedCharts
