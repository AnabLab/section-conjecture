import SectionConjecture.LogBound.JointPlan.Centres.CentredEntries
import SectionConjecture.LogBound.JointPlan.Centres.AmbientStability

/-!
# Variation of the centred coefficient and output registers

Trrank 193–196. The same monomial estimate covers the two registers.
In addition to the ordinary centring price, displacement costs one
factor of the degree cutoff and the change of the logarithmic centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial MarkedWires

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {B δ : ℝ}

theorem centred_monomial_sub_le {σ : Type} [Finite σ] {N n m : ℕ}
    (hN : Fintype.card (Low σ m) ≤ N) (hm : m ≤ n)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) {z w : σ → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B)
    (hd : ∀ j, ‖z j - w j‖ ≤ δ) (u v : Low σ m) :
    ‖(Extension.shift z (monomial u.val (1 : ℂ))).coeff v.val -
        (Extension.shift w (monomial u.val (1 : ℂ))).coeff v.val‖ ≤
      (n : ℝ) * δ * centredPrice N n B := by
  have eq (c : σ → ℂ) : (Extension.shift c (monomial u.val (1 : ℂ))).coeff v.val =
      jetCoeff σ m (Ambient.taylor m c (monomial u.val 1)) v := by
    rw [← JetHeight.proj_shift, jetCoeff_proj] <;> rfl
  have hb : 1 ≤ ((N : ℝ) + 1) * (1 + B) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (le_add_of_nonneg_right hB)
  have le := u.prop.le.trans hm
  rw [eq z, eq w, ← Pi.sub_apply, ← map_sub]
  refine (norm_le_pi_norm _ v).trans
    ((norm_jetCoeff_taylor_sub_monomial_le (n := m) (le_add_of_nonneg_right hB)
      (fun j => add_le_add le_rfl (hz j)) (fun j => add_le_add le_rfl (hw j))
      hδ hd _ u.val rfl).trans ?_)
  refine mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hδ)
    ((pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hb le))
    (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hN).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem centredCoeff_entry_sub_le {N n : ℕ} (hN : Fintype.card (Low (Fin h) R) ≤ N)
    (hR : 0 < R) (hn : R ≤ n) (hB : 0 ≤ B) (hδ : 0 ≤ δ) {z w : Fin h → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B) (hd : ∀ j, ‖z j - w j‖ ≤ δ)
    (l a : Coeff h d R) :
    ‖centredCoeff z (Pi.single a 1) l - centredCoeff w (Pi.single a 1) l‖ ≤
      (n : ℝ) * δ * centredPrice N n B := by
  classical
  change ‖(Extension.shift z (Extension.row (Pi.single a 1) l.1)).coeff
    (Finsupp.equivFunOnFinite.symm l.2.exp) -
    (Extension.shift w (Extension.row (Pi.single a 1) l.1)).coeff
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
    exact centred_monomial_sub_le hN hn hB hδ hz hw hd
      ⟨Finsupp.equivFunOnFinite.symm a.2.exp,
        by rw [degree_equivFunOnFinite_symm]; have := a.2.degree_le; omega⟩
      ⟨Finsupp.equivFunOnFinite.symm l.2.exp,
        by rw [degree_equivFunOnFinite_symm]; have := l.2.degree_le; omega⟩
  · have heq : Extension.row (Pi.single a 1) l.1 = 0 := by
      simp [Extension.row, polynomial, Pi.single_apply, Prod.ext_iff, he]
    rw [heq, map_zero, map_zero, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_centredPrice _ _ hB))

theorem centredOut_entry_sub_le (A : HodgeData S H) {N n : ℕ}
    (hN : Fintype.card S.output.α ≤ N) (hn : 2 * R - 1 ≤ n) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    {z w : A.outputVariables.α → ℂ} (hz : ∀ j, ‖z j‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B)
    (hd : ∀ j, ‖z j - w j‖ ≤ δ) (l a : S.output.α) :
    ‖centredOut A z (Pi.single a 1) l - centredOut A w (Pi.single a 1) l‖ ≤
      (n : ℝ) * δ * centredPrice N n B := by
  have heq : Extension.out A (Pi.single a 1) = monomial (A.outputColumns a).val 1 := by
    unfold Extension.out
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  change ‖(Extension.shift z (Extension.out A (Pi.single a 1))).coeff
    (A.outputColumns l).val - (Extension.shift w (Extension.out A (Pi.single a 1))).coeff
    (A.outputColumns l).val‖ ≤ _
  rw [heq]
  exact centred_monomial_sub_le ((Fintype.card_congr A.outputColumns).symm.le.trans hN)
    hn hB hδ hz hw hd (A.outputColumns a) (A.outputColumns l)

end SectionConjecture.LogBound.JointPlan.Centres
