import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tools for specialization at roots of unity

Roots of unity are Zariski dense in an algebraically closed field of
characteristic zero. They have height zero, and a fixed polynomial raises
the height at most linearly. An element of the fraction field of a
valuation ring with a polynomial relation whose leading coefficient is a
unit belongs to the ring.
-/

open OAI.NumberTheory.Transcendence.Arith MvPolynomial

namespace SectionConjecture.LogBound.RootsOfUnity

section Roots

variable (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]

/-- An algebraically closed field of characteristic zero has infinitely many roots
of unity: iterate square roots of `-1`. -/
theorem infinite_rootsOfUnity : {z : K | ∃ n, 0 < n ∧ z ^ n = 1}.Infinite := by
  choose sq hsq using fun x : K => IsAlgClosed.exists_pow_nat_eq x two_pos
  let r : ℕ → K := fun k => Nat.rec (-1) (fun _ y => sq y) k
  have hr (k : ℕ) : r k ^ 2 ^ k = -1 := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      change sq (r k) ^ 2 ^ (k + 1) = -1
      rw [pow_succ', pow_mul, hsq, ih]
  have hn : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    exact two_ne_zero h2
  have hone (k l : ℕ) (h : k < l) : r k ^ 2 ^ l = 1 := by
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt h)
    rw [hc, pow_mul, pow_succ, pow_mul, hr, neg_one_sq, one_pow]
  refine Set.infinite_of_injective_forall_mem (f := r) ?_ fun k =>
    ⟨2 ^ (k + 1), by positivity, by rw [pow_succ, pow_mul, hr, neg_one_sq]⟩
  intro k l h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hkl
  · exact hn ((hr l).symm.trans (h ▸ hone k l hkl))
  · exact hn ((hr k).symm.trans (h.symm ▸ hone l k hkl))

variable {K}

/-- A nonzero polynomial does not vanish at some tuple of roots of unity. -/
theorem exists_rootsOfUnity_eval_ne_zero {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    ∃ ζ : σ → K, (∀ i, ∃ n, 0 < n ∧ ζ i ^ n = 1) ∧ eval ζ Q ≠ 0 := by
  by_contra! h
  apply hQ
  refine funext_set (fun _ => {z : K | ∃ n, 0 < n ∧ z ^ n = 1})
    (fun _ => infinite_rootsOfUnity K) fun x hx => ?_
  rw [map_zero]
  exact h x fun i => hx i trivial

end Roots

section Heights

variable {k K σ : Type*} [Field k] [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Algebra k K] [Fintype σ]

/-- Roots of unity have height zero. -/
theorem affineHeight_eq_zero_of_rootsOfUnity {ζ : σ → K} (h : ∀ i, ∃ n, 0 < n ∧ ζ i ^ n = 1) :
    affineHeight ζ = 0 := by
  refine le_antisymm ((affineHeight_le_sum ζ).trans (le_of_eq ?_)) (affineHeight_nonneg ζ)
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨n, hn, h⟩ := h i
  exact height_eq_zero_of_pow_eq_one hn.ne' h

/-- A fixed polynomial raises the height at most linearly. -/
theorem exists_height_aeval_le (P : MvPolynomial σ k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y : σ → K, height (aeval y P) ≤ A + B * affineHeight y := by
  classical
  let c (m : σ →₀ ℕ) : K := algebraMap k K (P.coeff m)
  let deg (m : σ →₀ ℕ) : ℝ := ∑ i, (m i : ℝ)
  refine ⟨Real.log P.support.card + ∑ m ∈ P.support, height (c m),
    ∑ m ∈ P.support, deg m, ?_, ?_, fun y => ?_⟩
  · exact add_nonneg (Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun m _ => height_nonneg _)
  · exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hy := Set.finite_range y
  have hterm (m : σ →₀ ℕ) :
      height (c m * ∏ i, y i ^ m i) ≤ height (c m) + deg m * affineHeight y := by
    refine (height_mul_le _ _).trans (add_le_add_right ?_ _)
    refine (height_prod_le _ _).trans ?_
    simp only [height_pow, deg, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (height_le_affineHeight hy i) (Nat.cast_nonneg _)
  rw [aeval_def, eval₂_eq']
  refine (height_sum_le _ _).trans ?_
  rw [add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact add_le_add_right (Finset.sum_le_sum fun m _ => hterm m) _

end Heights

section Valuation

variable {K Ω : Type*} [Field K] [CommRing Ω] (W : ValuationSubring K) (ψ : W →+* Ω)

/-- A root of a polynomial over a valuation ring whose leading coefficient survives a
local residue map lies in the ring. -/
theorem mem_of_aeval_eq_zero (hψ : ∀ x : W, ψ x ≠ 0 → IsUnit x) {f : Polynomial W} {y : K}
    (hf : Polynomial.aeval y f = 0) (hl : ψ f.leadingCoeff ≠ 0) : y ∈ W := by
  obtain ⟨u, hu⟩ := hψ _ hl
  have hm : (Polynomial.C (↑u⁻¹ : W) * f).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hi : IsIntegral W y :=
    ⟨_, hm, by rw [← Polynomial.aeval_def, map_mul, hf, mul_zero]⟩
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hx]
  exact x.property

theorem map_ne_zero_of_isUnit [Nontrivial Ω] {x : W} (hx : IsUnit x) : ψ x ≠ 0 :=
  (hx.map ψ).ne_zero

end Valuation

end SectionConjecture.LogBound.RootsOfUnity
