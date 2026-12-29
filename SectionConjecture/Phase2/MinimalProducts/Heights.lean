import SectionConjecture.Masser.S8.Poincare.HeightMap
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Height estimates with uniform constants

Bounds for the heights of the values of forms, of linear forms with bounded natural coefficients,
and of the roots of polynomials whose coefficients are given by few summands. They are used for the
heights of the points on the components of a hypersurface section in §5 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `05-minimal.tex`, proof of `prop:minimal-products`).
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k : Type} [Field k] {σ : Type} [Fintype σ]

/-- The exponents of the monomials of degree `e`. -/
noncomputable def expo [DecidableEq σ] (e : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ e

/-- An exponent vector belongs to `expo e` if and only if the sum of its entries is `e`. -/
theorem mem_expo [DecidableEq σ] {e : ℕ} {a : σ →₀ ℕ} : a ∈ expo e ↔ ∑ i, a i = e := by
  simp [expo, Finset.mem_finsuppAntidiag]

/-- The support of a homogeneous polynomial of degree `e` is contained in `expo e`. -/
theorem support_subset_expo [DecidableEq σ] {e : ℕ} {P : MvPolynomial σ k}
    (hP : P.IsHomogeneous e) : P.support ⊆ expo e := fun a ha => by
  rw [mem_expo, ← hP (mem_support_iff.mp ha), Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ fun _ => by simp]
  simp

/-- The value of a form as a sum over all monomials of its degree. -/
theorem aeval_eq_sum_expo [DecidableEq σ] {A : Type*} [CommRing A] [Algebra k A] {e : ℕ}
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous e) (x : σ → A) :
    aeval x P = ∑ a ∈ expo e, algebraMap k A (P.coeff a) * ∏ i, x i ^ a i := by
  rw [aeval_def, eval₂_eq']
  exact Finset.sum_subset (support_subset_expo hP) fun a _ ha => by
    rw [notMem_support_iff.mp ha, map_zero, zero_mul]

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Heights of the values of forms of degree `e`. -/
theorem exists_height_eval_le (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (σ : Type) [Fintype σ] (e : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ P : MvPolynomial σ k, P.IsHomogeneous e → ∀ (x : σ → k) (T : ℝ), 1 ≤ T →
        affineHeight P.coeff ≤ T → affineHeight x ≤ T → height (eval x P) ≤ C * T := by
  classical
  refine ⟨Real.log (expo (σ := σ) e).card + 1 + e, by positivity,
    fun P hP x T hT hPT hxT => ?_⟩
  have he := SectionConjecture.Masser.S8b.affineHeight_sum_monomials_le
    (fun _ : Unit => P.support) (fun _ a => P.coeff a)
    e (expo (σ := σ) e).card
    (fun _ a ha => (hP.degree_eq_sum_deg_support ha).symm.le)
    (fun _ => Finset.card_le_card (support_subset_expo hP)) x
  change height (∑ a ∈ P.support,
    P.coeff a * ∏ i ∈ a.support, x i ^ a i) ≤ _ at he
  rw [← MvPolynomial.eval_eq] at he
  have hc :
      affineHeight (fun q : Σ _ : Unit, {a // a ∈ P.support} =>
        P.coeff q.2.1) ≤ T :=
    (affineHeight_comp_le (finiteRange_mvCoeff P)
      (fun q : Σ _ : Unit, {a // a ∈ P.support} => q.2.1)).trans hPT
  have hl := Real.log_natCast_nonneg (expo (σ := σ) e).card
  calc height (eval x P)
      ≤ Real.log (expo (σ := σ) e).card + T + e * T :=
        he.trans (by gcongr)
    _ ≤ (Real.log (expo (σ := σ) e).card + 1 + e) * T := by
        nlinarith

/-- Heights of the values of linear forms with natural coefficients at most `B`. -/
theorem exists_height_lin_le (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (σ : Type) [Fintype σ] (B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : σ → k, (∀ j, ∃ x : ℕ, x ≤ B ∧ t j = x) → ∀ (x : σ → k) (T : ℝ), 1 ≤ T →
        affineHeight x ≤ T → height (∑ j, t j * x j) ≤ C * T := by
  let H : ℝ := ∑ x ∈ Finset.range (B + 1), height (x : k)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => height_nonneg _
  refine ⟨Real.log (Finset.univ : Finset σ).card + ∑ _j : σ, (H + 1), by
    have := Real.log_natCast_nonneg (Finset.univ : Finset σ).card
    positivity, fun t ht x T hT hxT => ?_⟩
  have hl : 0 ≤ Real.log (Finset.univ : Finset σ).card := Real.log_natCast_nonneg _
  rw [add_mul, Finset.sum_mul]
  refine (height_sum_le _ _).trans (add_le_add (le_mul_of_one_le_right hl hT)
    (Finset.sum_le_sum fun j _ => ?_))
  refine (height_mul_le _ _).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ ((height_le_affineHeight (Set.finite_range x) j).trans hxT)
  obtain ⟨y, hy, hty⟩ := ht j
  rw [hty]
  exact (Finset.single_le_sum (f := fun x : ℕ => height (x : k)) (fun _ _ => height_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))).trans (le_mul_of_one_le_right hH hT)

/-- The height of a root of a polynomial with coefficients of few summands. -/
theorem height_root_sum_le {ι : Type} [Fintype ι] {N : ℕ} (b : ι → ℕ) (hb : ∀ x, b x ≤ N)
    (y : ι → k) {A : ℝ} (hy : ∀ x, height (y x) ≤ A) {ζ : k}
    (h0 : ∑ x, Polynomial.monomial (b x) (y x) ≠ 0) (hζ : ∑ x, y x * ζ ^ b x = 0) :
    height ζ ≤ Real.log 2 + (N + 1) * (Real.log (Fintype.card ι) + Fintype.card ι * A) := by
  classical
  set f := ∑ x, Polynomial.monomial (b x) (y x)
  have hroot : f.IsRoot ζ := by
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← hζ]
    exact Finset.sum_congr rfl fun x _ => Polynomial.eval_monomial
  refine (height_root_le h0 hroot).trans ?_
  gcongr
  have hA : 0 ≤ (Fintype.card ι : ℝ) * A := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨x⟩⟩
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((height_nonneg _).trans (hy x))
  have hcoeff (i : ℕ) : f.coeff i = ∑ x, if b x = i then y x else 0 := by
    simp [f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have h1 : affineHeight f.coeff ≤ affineHeight fun i : Fin (N + 1) => f.coeff i := by
    refine affineHeight_le_allow_zero (Set.finite_range _) fun i => ?_
    by_cases hi : i ≤ N
    · exact Set.mem_insert_of_mem _ ⟨⟨i, by omega⟩, rfl⟩
    · refine Set.mem_insert_iff.mpr (.inl ?_)
      rw [hcoeff]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h : b x = i => hi (h ▸ hb x)
  refine ((projectiveHeight_le_affineHeight _).trans (h1.trans (affineHeight_le_sum _))).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (Fintype.card ι) + Fintype.card ι * A)
    fun i _ => ?_).trans_eq (by simp; ring)
  rw [hcoeff]
  refine (height_sum_le _ _).trans ?_
  rw [Finset.card_univ]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ A fun x _ => ?_).trans_eq (by simp)
  split_ifs
  · exact hy x
  · rw [height_zero]
    exact (height_nonneg _).trans (hy x)

/-- Scaling a nonzero vector so that its affine height is its projective height. -/
theorem exists_smul_affineHeight {v : σ → k} (hv : v ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ affineHeight (c • v) = projectiveHeight v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine ⟨(v i)⁻¹, inv_ne_zero hi, ?_⟩
  rw [← affineHeight_ratios (Set.finite_range v) hi]
  congr 1
  funext j
  simp [div_eq_inv_mul]

end SectionConjecture.Phase2.MinimalProducts
