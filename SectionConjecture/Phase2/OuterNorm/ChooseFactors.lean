import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Choosing the special-fibre factors of the outer norm equation

At the ordinary nodes we prescribe values by taking roots in the residue
field. A multiple of the nodal polynomial raises the interpolant to full
degree and prevents zeros at a prescribed finite set of other points.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k : Type*} [Field k]

/-- Interpolate on `S` at degree exactly `S.card`, avoiding zeros on `T`. -/
theorem exists_interpolant_avoiding [Infinite k] (S T : Finset k)
    (hST : ∀ x ∈ T, x ∉ S) (v : k → k) :
    ∃ Q : k[X], Q.natDegree = S.card ∧ (∀ x ∈ S, Q.eval x = v x) ∧
      ∀ x ∈ T, Q.eval x ≠ 0 := by
  classical
  let D := Lagrange.nodal S (id : k → k)
  let P := Lagrange.interpolate S (id : k → k) v
  let bad (x : k) := -(P.eval x) / D.eval x
  obtain ⟨u, hu⟩ := (insert 0 (T.image bad)).exists_notMem
  have hu0 : u ≠ 0 := fun h ↦ hu (Finset.mem_insert.mpr (.inl h))
  have hd : (C u * D).degree = (S.card : WithBot ℕ) := by
    rw [degree_C_mul hu0]
    exact Lagrange.degree_nodal
  have hp : P.degree < (C u * D).degree := by
    rw [hd]
    exact Lagrange.degree_interpolate_lt v Function.injective_id.injOn
  refine ⟨P + C u * D, natDegree_eq_of_degree_eq_some
    ((degree_add_eq_right_of_degree_lt hp).trans hd), ?_, ?_⟩
  · intro x hx
    have hP : P.eval x = v x := Lagrange.eval_interpolate_at_node v
      Function.injective_id.injOn hx
    have hD : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
    rw [eval_add, eval_mul, hD, mul_zero, add_zero, hP]
  · intro x hx hzero
    have hD : D.eval x ≠ 0 := by
      apply Lagrange.eval_nodal_not_at_node (s := S) (v := id)
      intro i hi he
      apply hST x hx
      rw [he]
      exact hi
    rw [eval_add, eval_mul, eval_C] at hzero
    have he : u = bad x := (eq_div_iff hD).mpr (eq_neg_of_add_eq_zero_right hzero)
    exact hu (Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨x, hx, he.symm⟩)))

/-- Choose full-degree coprime factors for the two components. The product
divisibility expresses the gluing condition at the remaining nodes. -/
theorem exists_gluing_factors [IsAlgClosed k] {q d : ℕ} (hq : 0 < q)
    {a b : k} (S : Finset k) (ha : a ∉ S) (hb : b ∉ S) (hcard : S.card = d) :
    ∃ Q R : k[X], Q.natDegree = d ∧ R.natDegree = d ∧
      Q.eval a ≠ 0 ∧ Q.eval b ≠ 0 ∧ R.eval a ≠ 0 ∧ R.eval b ≠ 0 ∧
      IsCoprime Q R ∧
      (∏ x ∈ S, (X - C x)) ∣ (X - C b) ^ (q - 2) * R ^ q - (X - C a) ^ (q - 2) * Q ^ q := by
  classical
  obtain ⟨r, hr⟩ := (insert a (insert b S)).exists_notMem
  simp only [Finset.mem_insert, not_or] at hr
  let R : k[X] := (X - C r) ^ d
  have hR (x : k) (hx : x ≠ r) : R.eval x ≠ 0 := by
    dsimp [R]
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hx)
  let ratio (x : k) := (x - b) ^ (q - 2) * R.eval x ^ q / (x - a) ^ (q - 2)
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun x : k ↦
    IsAlgClosed.exists_pow_nat_eq (ratio x) hq
  let T : Finset k := {a, b, r}
  have hST : ∀ x ∈ T, x ∉ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hr.2.2
  obtain ⟨Q, hQ, hQS, hQT⟩ := exists_interpolant_avoiding S T hST v
  have hQr : Q.eval r ≠ 0 := hQT r (by simp [T])
  have hc : IsCoprime (X - C r) Q :=
    (irreducible_X_sub_C r).coprime_iff_not_dvd.mpr fun h ↦ hQr (dvd_iff_isRoot.mp h)
  refine ⟨Q, R, hQ.trans hcard, ?_, hQT a (by simp [T]), hQT b (by simp [T]),
    hR a (Ne.symm hr.1), hR b (Ne.symm hr.2.1), hc.symm.pow_right, ?_⟩
  · rw [show R = (X - C r) ^ d from rfl, natDegree_pow, natDegree_X_sub_C, mul_one]
  · refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun x hx ↦ ?_)
    · exact pairwise_coprime_X_sub_C Function.injective_id hij
    · have hxa : x ≠ a := by
        rintro rfl
        exact ha hx
      have hden : (x - a) ^ (q - 2) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hxa)
      apply dvd_iff_isRoot.mpr
      simp only [IsRoot.def, eval_sub, eval_mul, eval_pow, eval_X, eval_C, hQS x hx,
        hv x, sub_eq_zero]
      exact (mul_div_cancel₀ _ hden).symm

end SectionConjecture.Phase2.OuterNorm
