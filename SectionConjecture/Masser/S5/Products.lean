import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-!
# S5a. Cartesian products (Masser 1984, Lemma 5)

If a nonzero polynomial of total degree `≤ D` in `t` blocks of `n` variables vanishes on
`Sᵗ`, then a nonzero polynomial of total degree `≤ D` in `n` variables vanishes on `S`.

Induction on `t`. Write a point of `S^(t+1)` as `(x', y)` with `x' ∈ Sᵗ`, `y ∈ S`. If
`P(x', ·)` is a nonzero polynomial for some `x' ∈ Sᵗ`, it is the required polynomial.
Otherwise `P(x', y₀)` vanishes for all `x' ∈ Sᵗ` and every `y₀ ∈ ℂⁿ`; choosing `(x₀, y₀)`
with `P(x₀, y₀) ≠ 0`, the polynomial `P(·, y₀)` is nonzero and vanishes on `Sᵗ`.
-/

namespace SectionConjecture.Masser

open MvPolynomial

namespace Cartesian

/-- Substituting polynomials of degree at most one does not increase the total degree. -/
lemma totalDegree_aeval_le {ι κ : Type*} (p : MvPolynomial ι ℂ) (u : ι → MvPolynomial κ ℂ)
    (hu : ∀ i, (u i).totalDegree ≤ 1) : (aeval u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ m.support) => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left (m i) (hu i)).trans_eq (Nat.mul_one _)))).trans ?_
  exact le_totalDegree hm

lemma eval_aeval {ι κ : Type*} (y : κ → ℂ) (f : ι → MvPolynomial κ ℂ)
    (p : MvPolynomial ι ℂ) : eval y (aeval f p) = eval (fun i => eval y (f i)) p := by
  simpa using comp_aeval_apply (R := ℂ) (f := f) (aeval y) p

variable {t n : ℕ}

/-- Substitute constants `x'` for the first `t` blocks. -/
noncomputable def specFirst (x' : Fin t → Fin n → ℂ) (ij : Fin (t + 1) × Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Fin.snoc (α := fun _ => Fin n → MvPolynomial (Fin n) ℂ) (fun i j => C (x' i j))
    (fun j => X j) ij.1 ij.2

/-- Substitute constants `y₀` for the last block. -/
noncomputable def specLast (y₀ : Fin n → ℂ) (ij : Fin (t + 1) × Fin n) :
    MvPolynomial (Fin t × Fin n) ℂ :=
  Fin.snoc (α := fun _ => Fin n → MvPolynomial (Fin t × Fin n) ℂ) (fun i j => X (i, j))
    (fun j => C (y₀ j)) ij.1 ij.2

lemma totalDegree_specFirst_le (x' : Fin t → Fin n → ℂ) (ij : Fin (t + 1) × Fin n) :
    (specFirst x' ij).totalDegree ≤ 1 := by
  obtain ⟨i, j⟩ := ij
  induction i using Fin.lastCases with
  | last => simp [specFirst, totalDegree_X]
  | cast i => simp [specFirst]

lemma totalDegree_specLast_le (y₀ : Fin n → ℂ) (ij : Fin (t + 1) × Fin n) :
    (specLast (t := t) y₀ ij).totalDegree ≤ 1 := by
  obtain ⟨i, j⟩ := ij
  induction i using Fin.lastCases with
  | last => simp [specLast]
  | cast i => simp [specLast, totalDegree_X]

lemma eval_specFirst (x' : Fin t → Fin n → ℂ) (y : Fin n → ℂ) :
    (fun ij => eval y (specFirst x' ij)) =
      fun ij : Fin (t + 1) × Fin n => Fin.snoc (α := fun _ => Fin n → ℂ) x' y ij.1 ij.2 := by
  funext ⟨i, j⟩
  induction i using Fin.lastCases with
  | last => simp [specFirst]
  | cast i => simp [specFirst]

lemma eval_specLast (x' : Fin t → Fin n → ℂ) (y₀ : Fin n → ℂ) :
    (fun ij => eval (fun ij' : Fin t × Fin n => x' ij'.1 ij'.2) (specLast y₀ ij)) =
      fun ij : Fin (t + 1) × Fin n => Fin.snoc (α := fun _ => Fin n → ℂ) x' y₀ ij.1 ij.2 := by
  funext ⟨i, j⟩
  induction i using Fin.lastCases with
  | last => simp [specLast]
  | cast i => simp [specLast]

end Cartesian

open Cartesian in
theorem exists_poly_of_cartesian {n t D : ℕ} (S : Set (Fin n → ℂ))
    (P : MvPolynomial (Fin t × Fin n) ℂ) (hP0 : P ≠ 0) (hdeg : P.totalDegree ≤ D)
    (hvan : ∀ x : Fin t → Fin n → ℂ, (∀ i, x i ∈ S) → eval (fun ij => x ij.1 ij.2) P = 0) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ y ∈ S, eval y Q = 0 := by
  induction t with
  | zero =>
    exfalso
    apply hP0
    apply MvPolynomial.funext
    intro z
    have hz : z = fun ij : Fin 0 × Fin n => (Fin.elim0 : Fin 0 → Fin n → ℂ) ij.1 ij.2 :=
      funext fun ij => ij.1.elim0
    rw [hz, hvan _ (fun i => i.elim0), map_zero]
  | succ t ih =>
    have hsnoc (x' : Fin t → Fin n → ℂ) (hx' : ∀ i, x' i ∈ S) (y : Fin n → ℂ) (hy : y ∈ S) :
        ∀ i, Fin.snoc (α := fun _ => Fin n → ℂ) x' y i ∈ S := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa using hy
      | cast i => simpa using hx' i
    by_cases h : ∃ x' : Fin t → Fin n → ℂ, (∀ i, x' i ∈ S) ∧ aeval (specFirst x') P ≠ 0
    · obtain ⟨x', hx', hne⟩ := h
      refine ⟨aeval (specFirst x') P, hne,
        (totalDegree_aeval_le P _ (totalDegree_specFirst_le x')).trans hdeg, fun y hy => ?_⟩
      rw [eval_aeval, eval_specFirst]
      exact hvan _ (hsnoc x' hx' y hy)
    · push Not at h
      obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hP0 (MvPolynomial.funext fun z => by simpa using hcon z)
      let x₀ : Fin t → Fin n → ℂ := fun i j => z (Fin.castSucc i, j)
      let y₀ : Fin n → ℂ := fun j => z (Fin.last t, j)
      have hz' : z = fun ij : Fin (t + 1) × Fin n =>
          Fin.snoc (α := fun _ => Fin n → ℂ) x₀ y₀ ij.1 ij.2 := by
        funext ⟨i, j⟩
        induction i using Fin.lastCases with
        | last => simp [y₀]
        | cast i => simp [x₀]
      refine ih (aeval (specLast y₀) P) ?_
        ((totalDegree_aeval_le P _ (totalDegree_specLast_le y₀)).trans hdeg) ?_
      · intro h0
        apply hz
        have := congrArg (eval (fun ij : Fin t × Fin n => x₀ ij.1 ij.2)) h0
        rw [eval_aeval, eval_specLast, map_zero, ← hz'] at this
        exact this
      · intro x' hx'
        rw [eval_aeval, eval_specLast, ← eval_specFirst, ← eval_aeval, h x' hx', map_zero]

end SectionConjecture.Masser
