import SectionConjecture.LogBound.Equations.Nilpotent

/-!
# First-order elimination for Lemma 12.2

The coordinates of a jet differ from the central value by elements
of a nilpotent ideal. Reduce modulo its square, apply the Jacobian
equations, and then lift generation to all orders.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Equations.Jet

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {σ : Type} [Fintype σ]

/-- The linear part of the Taylor expansion, evaluated on a tuple
of displacements. -/
def linear (a : σ → k) (u : σ → A) (p : MvPolynomial σ k) : A :=
  ∑ i, algebraMap k A (aeval a (pderiv i p)) * u i

variable (a : σ → k) (u : σ → A)

theorem linear_add (p q : MvPolynomial σ k) :
    linear a u (p + q) = linear a u p + linear a u q := by
  simp only [linear, map_add, add_mul, Finset.sum_add_distrib]

theorem linear_mul_X (p : MvPolynomial σ k) (j : σ) :
    linear a u (p * X j) = linear a u p * algebraMap k A (a j) +
      algebraMap k A (aeval a p) * u j := by
  classical
  simp only [linear, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    aeval_X, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_eq_single j]
  · rw [pderiv_X_self, map_one, map_one, mul_one]
  · intro i _ hi
    rw [pderiv_X_of_ne hi.symm, map_zero, map_zero, mul_zero, zero_mul]
  · simp

/-- All terms of order two and above vanish here. -/
theorem taylor (hu : ∀ i j, u i * u j = 0) (p : MvPolynomial σ k) :
    aeval (fun i => algebraMap k A (a i) + u i) p =
      algebraMap k A (aeval a p) + linear a u p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linear]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, linear_add, add_add_add_comm]
  | mul_X p j hp =>
    have hz : linear a u p * u j = 0 := by
      simp only [linear, Finset.sum_mul, mul_assoc, hu, mul_zero, Finset.sum_const_zero]
    rw [map_mul, hp, aeval_X, map_mul, aeval_X, map_mul, linear_mul_X]
    rw [add_mul, mul_add, mul_add, hz]
    ring

variable {a u} {h : ℕ} {E : Relations.System k σ h}

/-- Solve one pivot row. Every term other than the pivot is either
a free coordinate or zero. The division is by a ground-field scalar. -/
theorem solve (he : E.At a) (hu : ∀ j : ↥(E.freeᶜ), linear a u (E.poly j) = 0)
    (B : Subalgebra k A) (hB : ∀ i ∈ E.free, u i ∈ B) (i : σ) : u i ∈ B := by
  classical
  by_cases hi : i ∈ E.free
  · exact hB i hi
  let j : ↥(E.freeᶜ) := ⟨i, hi⟩
  let c (t : σ) := aeval a (pderiv t (E.poly j))
  let f (t : σ) := algebraMap k A (c t) * u t
  have hf : (∑ t ∈ Finset.univ.erase i, f t) ∈ B := by
    apply B.sum_mem
    intro t ht
    by_cases ht' : t ∈ E.free
    · exact B.mul_mem (B.algebraMap_mem (c t)) (hB t ht')
    let j' : ↥(E.freeᶜ) := ⟨t, ht'⟩
    have hn : j' ≠ j := fun eq => (Finset.mem_erase.mp ht).1 (congrArg Subtype.val eq)
    have hv : pderiv t (E.poly j) = 0 := E.offdiag j j' hn
    simp only [f, c, hv, map_zero, zero_mul, B.zero_mem]
  have hz : (∑ t ∈ Finset.univ.erase i, f t) + f i = 0 :=
    (Finset.sum_erase_add _ f (Finset.mem_univ i)).trans (hu j)
  have hm : f i ∈ B := by
    rw [eq_neg_of_add_eq_zero_right hz]
    exact B.neg_mem hf
  have hc : c i ≠ 0 := he.pivot j
  have H := B.mul_mem (B.algebraMap_mem (c i)⁻¹) hm
  unfold f at H
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at H

/-- The free displacements generate the full jet algebra. The centre
can be any point where the chosen pivots stay nonzero. -/
theorem parameters (he : E.At a) (x : σ → A) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (hy : ∀ j, aeval x (E.poly j) = 0) (I : Ideal A)
    (hi : ∀ j, x j - algebraMap k A (a j) ∈ I) {d : ℕ} (hd : I ^ d = ⊥) :
    Algebra.adjoin k (Set.range fun j : E.free => x j.val - algebraMap k A (a j.val)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ k (I ^ 2)
  let u (j : σ) := q (x j - algebraMap k A (a j))
  have hu (j t : σ) : u j * u t = 0 := by
    unfold u
    rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul (hi j) (hi t)
  have ht : (fun j => algebraMap k (A ⧸ I ^ 2) (a j) + u j) = q ∘ x := by
    funext j
    rw [Function.comp_apply, show u j = _ from map_sub q _ _, AlgHom.commutes]
    exact add_sub_cancel _ _
  have hl (j : ↥(E.freeᶜ)) : linear a u (E.poly j) = 0 := by
    have h := taylor a u hu (E.poly j)
    rw [ht, Function.comp_def, ← comp_aeval_apply, hy, he.vanish, map_zero, map_zero, zero_add] at h
    exact h.symm
  let B := Algebra.adjoin k (Set.range fun j : E.free => x j.val - algebraMap k A (a j.val))
  have hm (j : σ) (hj : j ∈ E.free) : u j ∈ B.map q := by
    apply Subalgebra.mem_map.mpr
    exact ⟨_, Algebra.subset_adjoin (Set.mem_range_self (⟨j, hj⟩ : E.free)), rfl⟩
  apply generated B I hd hx
  intro j
  change (q ∘ x) j ∈ B.map q
  rw [← ht]
  exact (B.map q).add_mem ((B.map q).algebraMap_mem _) (solve he hl _ hm j)

end
end SectionConjecture.LogBound.Equations.Jet
