import SectionConjecture.Phase2.OuterNorm.Isolation

/-!
# What the chosen reduction forces on the lifted polynomials

The first factor P and the proposed root H have full degree after
reduction. Thus they already have full degree before reduction. At a the
first quotient vanishes in the special fibre, so the derivative of P
also vanishes there. The quotient B remains a unit at the same node.
-/

namespace SectionConjecture.Phase2.OuterNorm.Unknowns

open Polynomial

variable {A k : Type*} [CommRing A] [Field k] {d n q : ℕ}
  {a b u : A} {f : Unknowns A} {s : Parameters k d}

/-- The special solution controls the degrees, first derivative and
coprimality under reduction. The coefficient ring need not be a field. -/
theorem reduction_data (φ : A →+* k) (hq : 2 < q) (hd : 0 < d)
    (hu : φ u = 0)
    (ha : s.a = φ a) (hb : s.b = φ b) (h : s.Initial q n (f.map φ))
    (hf : f.Bounded n d) :
    let J := (X - C a) * (X - C b)
    let P := f.P q u J
    let H := f.H u J
    P.natDegree = n + 2 ∧ (P.map φ).natDegree = P.natDegree ∧ P.map φ ≠ 0 ∧
      IsCoprime (P.map φ) (f.B.map φ) ∧ H.natDegree = 2 * (d + 1) ∧
      (∃ e : A, P.eval a = u ^ (q - 1) * e) ∧
      φ (P.derivative.eval a) = 0 ∧ φ (f.B.eval a) ≠ 0 := by
  intro J P H
  have hj : J.map φ = s.J := by simp [J, Parameters.J, ha, hb]
  have hJ : J.natDegree ≤ 2 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le a) (natDegree_X_sub_C_le b)
  have hJ' : s.J.natDegree = 2 := by
    rw [Parameters.J, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hJ0 : s.J ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hp : P.map φ = s.J * (f.map φ).P₁ := by
    have hq1 : q - 1 ≠ 0 := by omega
    simp [P, Unknowns.P, map, hj, hu, zero_pow hq1]
  have hh : H.map φ = s.J * (f.map φ).H₁ := by
    simp [H, Unknowns.H, map, hj, hu]
  have hP0 : (f.map φ).P₁ ≠ 0 := by
    have hv := h.good
    intro hz
    simp [openValue, hz] at hv
  have hH0 : (f.map φ).H₁ ≠ 0 := by
    intro h0
    have hh' := h.degH
    rw [h0, natDegree_zero] at hh'
    omega
  have hpd : (P.map φ).natDegree = n + 2 := by
    rw [hp, natDegree_mul hJ0 hP0, hJ', h.degP, Nat.add_comm]
  have hhd : (H.map φ).natDegree = 2 * (d + 1) := by
    rw [hh, natDegree_mul hJ0 hH0, hJ', h.degH]
    omega
  have hP : P.natDegree = n + 2 :=
    (hf.degree_P q u hJ).antisymm (hpd.ge.trans natDegree_map_le)
  have hH : H.natDegree = 2 * (d + 1) :=
    ((hf.degree_H u hJ).trans (by omega)).antisymm (hhd.ge.trans natDegree_map_le)
  refine ⟨hP, hpd.trans hP.symm, hp.symm ▸ mul_ne_zero hJ0 hP0, ?_, hH, ?_, ?_, ?_⟩
  · rw [hp]
    exact h.coprime
  · exact ⟨f.e.eval a, by simp [P, Unknowns.P, J]⟩
  · rw [← eval_map_apply, ← derivative_map, hp, ← ha, derivative_mul, eval_add,
      eval_mul, h.vanish, mul_zero, eval_mul, show s.J.eval s.a = 0 by simp [Parameters.J],
      zero_mul, add_zero]
  · rw [← eval_map_apply, ← ha]
    exact h.unit

end SectionConjecture.Phase2.OuterNorm.Unknowns
