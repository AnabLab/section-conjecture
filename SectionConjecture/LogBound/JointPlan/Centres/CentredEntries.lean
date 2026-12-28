import SectionConjecture.LogBound.JointPlan.Centres.OutputPolynomial

/-!
# Inverses and entries for the two centred scalar registers

At the free-output restrictions the copy and the output can be
recentred independently. In each case the whole shifted polynomial is
retained, so the inverse is the same operation at the negative centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial MarkedWires

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

theorem row_centredCoeff (z : Fin h → ℂ) (D : Coeff h d R → ℂ) (μ : Request h d) :
    Extension.row (centredCoeff z D) μ = Extension.shift z (Extension.row D μ) := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree ≤ R - 1
  · have hs : ∑ i, m i = m.degree := (Finsupp.degree_eq_sum m).symm
    let ν : Request h (R - 1) := ⟨fun i => m i, hs.le.trans hm⟩
    have hν : Finsupp.equivFunOnFinite.symm ν.exp = m := by ext i; simp [ν]
    rw [← hν]
    exact coeff_polynomial (fun γ => centredCoeff z D (μ, γ)) ν
  · have hhigh : R - 1 < m.sum (fun _ e => e) := lt_of_not_ge hm
    have h₁ : (Extension.row (centredCoeff z D) μ).totalDegree ≤ R - 1 :=
      totalDegree_polynomial _
    have h₂ : (Extension.shift z (Extension.row D μ)).totalDegree ≤ R - 1 :=
      (Extension.totalDegree_shift_le z _).trans (totalDegree_polynomial _)
    rw [coeff_eq_zero_of_totalDegree_lt (h₁.trans_lt hhigh),
      coeff_eq_zero_of_totalDegree_lt (h₂.trans_lt hhigh)]

theorem centredCoeff_neg_centredCoeff (z : Fin h → ℂ) (D : Coeff h d R → ℂ) :
    centredCoeff (-z) (centredCoeff z D) = D := by
  funext a
  change (Extension.shift (-z) (Extension.row (centredCoeff z D) a.1)).coeff
    (Finsupp.equivFunOnFinite.symm a.2.exp) = _
  rw [row_centredCoeff, Extension.shift_neg_shift]
  exact coeff_polynomial (fun ν => D (a.1, ν)) a.2

theorem centredOut_neg_centredOut (A : HodgeData S H) (z : A.outputVariables.α → ℂ)
    (o : S.output.α → ℂ) : centredOut A (-z) (centredOut A z o) = o := by
  have he : Extension.out A (centredOut A z o) = Extension.shift z (Extension.out A o) :=
    Outputs.out_readPoly A _ ((Extension.totalDegree_shift_le z _).trans_lt
      (totalDegree_out_lt A A.order_pos o))
  funext a
  change (Extension.shift (-z) (Extension.out A (centredOut A z o))).coeff
    (A.outputColumns a).val = _
  rw [he, Extension.shift_neg_shift]
  exact coeff_out A o a

/-- A single price for any centred register with at most N monomials
and degree strictly below n. -/
def centredPrice (N n : ℕ) (B : ℝ) : ℝ := (((N : ℝ) + 1) * (1 + B)) ^ n

theorem one_le_centredPrice (N n : ℕ) {B : ℝ} (hB : 0 ≤ B) : 1 ≤ centredPrice N n B :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (le_add_of_nonneg_right hB))

private theorem centred_monomial_bound {σ : Type} [Finite σ] {N n m : ℕ}
    (hN : Fintype.card (Low σ m) ≤ N) (hm : m ≤ n) {B : ℝ} (hB : 0 ≤ B)
    {z : σ → ℂ} (hz : ∀ j, ‖z j‖ ≤ B) (u v : Low σ m) :
    ‖(Extension.shift z (monomial u.val (1 : ℂ))).coeff v.val‖ ≤ centredPrice N n B := by
  have hc := Outputs.norm_coeff_shift_neg_le (-z) (β := 1 + B) (by positivity)
    (fun j => by rw [Pi.neg_apply, norm_neg]; exact add_le_add le_rfl (hz j)) u v
  rw [neg_neg] at hc
  have hb : 1 ≤ ((N : ℝ) + 1) * (1 + B) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (le_add_of_nonneg_right hB)
  refine hc.trans ((pow_le_pow_left₀ (by positivity) ?_ _).trans
    (pow_le_pow_right₀ hb (u.prop.le.trans hm)))
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hN).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem centredCoeff_entry_le {N n : ℕ} (hN : Fintype.card (Low (Fin h) R) ≤ N)
    (hR : 0 < R) (hn : R ≤ n) {B : ℝ} (hB : 0 ≤ B) {z : Fin h → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ B) (l a : Coeff h d R) :
    ‖centredCoeff z (Pi.single a 1) l‖ ≤ centredPrice N n B := by
  classical
  change ‖(Extension.shift z (Extension.row (Pi.single a 1) l.1)).coeff
    (Finsupp.equivFunOnFinite.symm l.2.exp)‖ ≤ _
  by_cases he : l.1 = a.1
  · have heq : Extension.row (Pi.single a 1) l.1 =
        monomial (Finsupp.equivFunOnFinite.symm a.2.exp) 1 := by
      unfold Extension.row polynomial
      rw [Finset.sum_eq_single a.2]
      · simp [he]
      · intro j _ hj
        simp [Pi.single_apply, Prod.ext_iff, hj]
      · simp
    rw [heq]
    exact centred_monomial_bound hN hn hB hz
      ⟨Finsupp.equivFunOnFinite.symm a.2.exp,
        by rw [degree_equivFunOnFinite_symm]; have := a.2.degree_le; omega⟩
      ⟨Finsupp.equivFunOnFinite.symm l.2.exp,
        by rw [degree_equivFunOnFinite_symm]; have := l.2.degree_le; omega⟩
  · have heq : Extension.row (Pi.single a 1) l.1 = 0 := by
      simp [Extension.row, polynomial, Pi.single_apply, Prod.ext_iff, he]
    rw [heq, map_zero]
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact zero_le_one.trans (one_le_centredPrice _ _ hB)

theorem centredOut_entry_le (A : HodgeData S H) {N n : ℕ} (hN : Fintype.card S.output.α ≤ N)
    (hn : 2 * R - 1 ≤ n) {B : ℝ} (hB : 0 ≤ B) {z : A.outputVariables.α → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ B) (l a : S.output.α) :
    ‖centredOut A z (Pi.single a 1) l‖ ≤ centredPrice N n B := by
  have heq : Extension.out A (Pi.single a 1) = monomial (A.outputColumns a).val 1 := by
    unfold Extension.out
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  change ‖(Extension.shift z (Extension.out A (Pi.single a 1))).coeff
    (A.outputColumns l).val‖ ≤ _
  rw [heq]
  exact centred_monomial_bound ((Fintype.card_congr A.outputColumns).symm.le.trans hN)
    hn hB hz (A.outputColumns a) (A.outputColumns l)

end SectionConjecture.LogBound.JointPlan.Centres
