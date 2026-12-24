import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Ordered monomials in an ideal filtration

The ordered monomials in draft §5, Lemma 5.2 (`lem:approx`, `splitglobal.tex` lines 257–270).
If degree-one generators commute modulo the third ideal power, reordering a product changes it
only by a term of strictly larger degree.
-/

namespace SectionConjecture.Standard

variable {d : ℕ} {A : Type*} [Ring A]

/-- The monomial in `x` whose factors are written in increasing order of their indices. -/
def orderedMonomial (x : Fin d → A) (a : Fin d →₀ ℕ) : A :=
  ((List.finRange d).map (fun i ↦ x i ^ a i)).prod

private def exponentWord (a : Fin d →₀ ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun i ↦ List.replicate (a i) i)

private theorem length_exponentWord (a : Fin d →₀ ℕ) : (exponentWord a).length = a.degree := by
  rw [exponentWord, List.length_flatMap, Finsupp.degree_eq_sum]
  simp only [List.length_replicate]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem prod_map_exponentWord (x : Fin d → A) (a : Fin d →₀ ℕ) :
    ((exponentWord a).map x).prod = orderedMonomial x a := by
  unfold exponentWord orderedMonomial
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

private theorem exponentWord_append_perm (a b : Fin d →₀ ℕ) :
    (exponentWord a ++ exponentWord b).Perm (exponentWord (a + b)) := by
  unfold exponentWord
  generalize List.finRange d = l
  induction l with
  | nil => exact List.Perm.nil
  | cons i l ih =>
    simp only [List.flatMap_cons, Finsupp.add_apply, List.replicate_add, List.append_assoc] at ih ⊢
    exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (ih.append_left _))

private theorem word_prod_mem_pow (I : Ideal A) [I.IsTwoSided] (x : Fin d → A)
    (hx : ∀ i, x i ∈ I) (l : List (Fin d)) : (l.map x).prod ∈ I ^ l.length := by
  induction l with
  | nil => simp [Submodule.pow_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hx i) ih

private theorem word_prod_sub_mem_pow_of_perm (I : Ideal A) [I.IsTwoSided] (x : Fin d → A)
    (hx : ∀ i, x i ∈ I) (hcomm : ∀ i j, x i * x j - x j * x i ∈ I ^ 3)
    {l l' : List (Fin d)} (h : l.Perm l') :
    (l.map x).prod - (l'.map x).prod ∈ I ^ (l.length + 1) := by
  induction h with
  | nil => simp
  | cons i h ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_sub, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hx i) ih
  | swap i j l =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, ← mul_assoc, ← sub_mul,
      show l.length + 1 + 1 + 1 = 3 + l.length by omega, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul (hcomm _ _) (word_prod_mem_pow I x hx l)
  | trans h₁ _ ih₁ ih₂ =>
    rw [← h₁.length_eq] at ih₂
    simpa only [sub_add_sub_cancel] using (I ^ (_ + 1)).add_mem ih₁ ih₂

/-- An ordered monomial of degree `n` in generators from `I` belongs to `I ^ n`. -/
theorem orderedMonomial_mem_pow (I : Ideal A) [I.IsTwoSided] (x : Fin d → A)
    (hx : ∀ i, x i ∈ I) (a : Fin d →₀ ℕ) : orderedMonomial x a ∈ I ^ a.degree := by
  simpa only [prod_map_exponentWord, length_exponentWord] using
    word_prod_mem_pow I x hx (exponentWord a)

/-- In the associated graded ring, multiplying ordered monomials adds their exponent vectors
when pairwise commutators of generators lie in `I ^ 3`. -/
theorem orderedMonomial_mul_sub_mem_pow (I : Ideal A) [I.IsTwoSided] (x : Fin d → A)
    (hx : ∀ i, x i ∈ I) (hcomm : ∀ i j, x i * x j - x j * x i ∈ I ^ 3)
    (a b : Fin d →₀ ℕ) :
    orderedMonomial x a * orderedMonomial x b - orderedMonomial x (a + b) ∈
      I ^ (a.degree + b.degree + 1) := by
  simpa only [List.map_append, List.prod_append, prod_map_exponentWord, List.length_append,
    length_exponentWord] using word_prod_sub_mem_pow_of_perm I x hx hcomm (exponentWord_append_perm a b)

/-- The zero exponent vector gives the unit monomial. -/
@[simp]
theorem orderedMonomial_zero (x : Fin d → A) : orderedMonomial x 0 = 1 := by
  simp [orderedMonomial]

/-- A singleton exponent of one gives its generator. -/
@[simp]
theorem orderedMonomial_single (x : Fin d → A) (i : Fin d) :
    orderedMonomial x (Finsupp.single i 1) = x i := by
  let a : Fin d →₀ ℕ := Finsupp.single i 1
  have hlen : (exponentWord a).length = 1 := by simp [a, length_exponentWord]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
  have hi : i ∈ exponentWord a := by
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_finRange i, by simp [a]⟩
  have hij : i = j := by simpa [hj] using hi
  subst j
  change orderedMonomial x a = x i
  rw [← prod_map_exponentWord, hj]
  simp

/-- A monomial vanishes when one of its exponents reaches a nilpotence bound for its generator. -/
theorem orderedMonomial_eq_zero_of_pow_eq_zero (x : Fin d → A) (a : Fin d →₀ ℕ)
    (i : Fin d) {N : ℕ} (hpow : x i ^ N = 0) (hN : N ≤ a i) : orderedMonomial x a = 0 := by
  refine List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
  rw [hm, pow_add, hpow, zero_mul]

/-- Ordered monomials commute with a ring homomorphism applied to the generators. -/
theorem map_orderedMonomial {B : Type*} [Ring B] (f : A →+* B) (x : Fin d → A)
    (a : Fin d →₀ ℕ) : f (orderedMonomial x a) = orderedMonomial (fun i ↦ f (x i)) a := by
  simp only [orderedMonomial, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ map_pow f (x i) (a i))

end SectionConjecture.Standard
