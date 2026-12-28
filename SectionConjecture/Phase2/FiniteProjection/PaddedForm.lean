import OAI.Algebra.Determinantal.KernelCharts
import SectionConjecture.Phase2.FiniteProjection.Product

/-!
# Extending a form in one block to prescribed multidegree

This is the polynomial construction of a section on a product in §8 of
*The Abelian Zilber–Pink Conjecture* when one factor admits a cut.
-/

namespace SectionConjecture.Phase2.FiniteProjection

open MvPolynomial

variable {k K σ : Type} [Field k] [Field K] [Fintype σ] {t : ℕ}

/-- A power of a homogeneous form in one block extends to any prescribed multidegree
above its block degree, while retaining a nonzero value at a chosen tuple. Pad using
powers of one nonvanishing coordinate from each block. This is the degree adjustment
for §5, `prop:minimal-products` (1), and §8, `08-cut.tex`, lines 30–42, of
*The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
theorem exists_padded_form (f : K →+* k) (v : Fin t → σ → k) (hv : ∀ j, v j ≠ 0)
    (l : Fin t) {e : ℕ} (T : MvPolynomial σ K) (hT : (MvPolynomial.map f T).IsHomogeneous e)
    (hne : eval (v l) (MvPolynomial.map f T) ≠ 0) (M : Fin t → ℕ) (w : ℕ)
    (h : e * w ≤ M l) :
    ∃ A : MvPolynomial (Fin t × σ) K, IsMultiform M (MvPolynomial.map f A) ∧
      eval (fun a => v a.1 a.2) (MvPolynomial.map f A) ≠ 0 ∧
      (rename (Prod.mk l) (MvPolynomial.map f T)) ^ w ∣ MvPolynomial.map f A := by
  classical
  have hcoord (j : Fin t) : ∃ a : σ, v j a ≠ 0 := by
    by_contra! hz
    exact hv j (funext hz)
  choose a ha using hcoord
  let D (j : Fin t) : ℕ := M j - if j = l then e * w else 0
  let A : MvPolynomial (Fin t × σ) K := rename (Prod.mk l) T ^ w * ∏ j, X (j, a j) ^ D j
  have hmap : MvPolynomial.map f A = rename (Prod.mk l) (MvPolynomial.map f T) ^ w *
      ∏ j, (X (j, a j) : MvPolynomial (Fin t × σ) k) ^ D j := by
    simp only [A, map_mul, map_pow, map_rename, map_prod, map_X]
  refine ⟨A, ?_, ?_, ⟨_, hmap⟩⟩
  · intro d hd j
    let W (b : Fin t × σ) : ℕ := if b.1 = j then 1 else 0
    have hT' : (MvPolynomial.map f T).IsWeightedHomogeneous
        (fun _ => if l = j then (1 : ℕ) else 0) (if l = j then e else 0) := by
      by_cases hj : l = j
      · have he : (fun _ : σ => if l = j then (1 : ℕ) else 0) = 1 := by
          funext x
          simp [hj]
        rw [he]
        simpa [hj, IsHomogeneous] using hT
      · intro d' _
        simp [hj, Finsupp.weight_eq_sum]
    have hQ : (rename (Prod.mk l) (MvPolynomial.map f T)).IsWeightedHomogeneous W
        (if l = j then e else 0) :=
      OAI.PermanentBorder.Multigraded.homogeneous_rename _ W (Prod.mk l) (fun _ => rfl) hT'
    have hpad : IsWeightedHomogeneous W
        (∏ i : Fin t, (X (i, a i) : MvPolynomial (Fin t × σ) k) ^ D i) (D j) := by
      have hp := IsWeightedHomogeneous.prod Finset.univ
        (fun i : Fin t => (X (i, a i) : MvPolynomial (Fin t × σ) k) ^ D i)
        (fun i => D i • W (i, a i))
        (fun i _ => (isWeightedHomogeneous_X (R := k) W (i, a i)).pow (D i))
      have he : (∑ i : Fin t, D i • W (i, a i)) = D j := by
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [W, hi]) (by simp)]
        simp [W]
      rwa [he] at hp
    have hD : w • (if l = j then e else 0) + D j = M j := by
      by_cases hj : j = l
      · subst j
        simpa [D, nsmul_eq_mul, Nat.mul_comm w e] using Nat.add_sub_of_le h
      · simp [D, hj, Ne.symm hj]
    have hW := (hQ.pow w).mul hpad
    rw [← hmap, hD] at hW
    have hdeg := hW (mem_support_iff.mp hd)
    have hweight : Finsupp.weight W d = ∑ i : σ, d (j, i) := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp [W]
      · intro i _ hi
        simp [W, hi]
      · simp
    exact hweight.symm.trans hdeg
  · simp only [hmap, map_mul, map_pow, eval_rename_prod_mk, map_prod, eval_X]
    exact mul_ne_zero (pow_ne_zero _ hne)
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j))

end SectionConjecture.Phase2.FiniteProjection
