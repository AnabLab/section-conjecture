import SectionConjecture.LogBound.JointPlan.Centres.MultipliedCopy

/-!
# Entry bounds for the copied polynomial contribution

Each coefficient of an endpoint polynomial shifts the coefficient list of a
single lifted multiplier. The entry estimate therefore has no factor for
the number of requests, even though an arbitrary vector uses all the rows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open MvPolynomial

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

namespace Outputs

variable (A : HodgeData S H)

/-- The output list controls every coefficient, also beyond its cutoff. -/
theorem norm_coeff_out_le (o : S.output.α → ℂ) (m : A.outputVariables.α →₀ ℕ) :
    ‖(Extension.out A o).coeff m‖ ≤ ‖o‖ := by
  by_cases hm : m.degree < 2 * R - 1
  · let j := A.outputColumns.symm ⟨m, hm⟩
    have he : (Extension.out A o).coeff m = o j := by
      simpa only [j, Equiv.apply_symm_apply] using coeff_out A o j
    rw [he]
    exact norm_le_pi_norm o j
  · have hhigh : 2 * R - 1 ≤ m.sum (fun _ e => e) := le_of_not_gt hm
    have he : (Extension.out A o).coeff m = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        ((totalDegree_out_lt A A.order_pos o).trans_le hhigh)
    rw [he, norm_zero]
    exact norm_nonneg _

theorem norm_coeff_out_mul_monomial_le (o : S.output.α → ℂ)
    (m s : A.outputVariables.α →₀ ℕ) (a : ℂ) :
    ‖(Extension.out A o * monomial s a).coeff m‖ ≤ ‖o‖ * ‖a‖ := by
  classical
  have he : (Extension.out A o * monomial s a).coeff m =
      if s ≤ m then (Extension.out A o).coeff (m - s) * a else 0 :=
    MvPolynomial.coeff_mul_monomial' m s a (Extension.out A o)
  rw [he]
  split
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_coeff_out_le A o _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 400000 in
/-- The cost of a row is proportional to the sum of its coefficient norms.
Renaming the endpoint variables preserves the individual monomials. -/
theorem norm_readPoly_mul_endpoint_le (o : S.output.α → ℂ) (μ : Request h d)
    (q : Param S h d R → ℂ) (j : S.output.α) :
    ‖readPoly A (Extension.out A o * endpointPolynomial A μ q) j‖ ≤
      ‖o‖ * ∑ ν : Request h (R - 1), ‖Param.D q (μ, ν)‖ := by
  change ‖MvPolynomial.coeff (A.outputColumns j).val
    (Extension.out A o * rename A.endpointSlot (Extension.row (Param.D q) μ))‖ ≤ _
  rw [Extension.row, polynomial, map_sum, Finset.mul_sum, coeff_sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [rename_monomial]
  exact norm_coeff_out_mul_monomial_le A o _ _ _

end Outputs

variable {A : HodgeData S H} {b : Location A false} {E : Extension b} {B K : ℝ}

set_option maxHeartbeats 400000 in
/-- Bound the copied contribution by the coefficient mass of D alone. -/
theorem norm_multipliedCopy_apply_le (hconv : Conversion E B) (i : Fin R) (hK : 0 ≤ K)
    (hm : ∀ μ, JetBound K (copiedMultiplier E i μ))
    (q : Param S h d R → ℂ) (j : S.output.α) :
    ‖multipliedCopy E i q j‖ ≤ outJetSectionPrice (Fintype.card S.output.α) R B * K *
      ∑ e : Coeff h d R, ‖Param.D q e‖ := by
  have hB := zero_le_one.trans hconv.one_le
  rw [multipliedCopy, LinearMap.sum_apply, Finset.sum_apply,
    Fintype.sum_prod_type (fun e : Coeff h d R => ‖Param.D q e‖), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  let o := outJetSection E i (copiedMultiplier E i μ)
  have ho : ‖o‖ ≤ outJetSectionPrice (Fintype.card S.output.α) R B * K :=
    (norm_outJetSection_le hconv i _).trans
      (mul_le_mul_of_nonneg_left (norm_jetCoeff_le_of_jetBound hK (hm μ))
        (by unfold outJetSectionPrice; positivity))
  exact (Outputs.norm_readPoly_mul_endpoint_le A o μ q j).trans
    (mul_le_mul_of_nonneg_right ho (Finset.sum_nonneg fun _ _ => norm_nonneg _))

open Classical in
private theorem sum_D_single_le (a : Param S h d R) :
    (∑ e : Coeff h d R, ‖Param.D (Pi.single a 1 : Param S h d R → ℂ) e‖) ≤ 1 := by
  rcases a with a | e | a
  · simp [Param.D, Pi.single_apply]
  · rw [Finset.sum_eq_single e]
    · simp [Param.D]
    · intro z _ hz
      simp [Param.D, Pi.single_apply, hz]
    · simp
  · simp [Param.D, Pi.single_apply]

open Classical in
/-- Each matrix entry is bounded by the price of one lifted multiplier. -/
theorem multipliedCopy_entry_le (hconv : Conversion E B) (i : Fin R) (hK : 0 ≤ K)
    (hm : ∀ μ, JetBound K (copiedMultiplier E i μ)) (a : Param S h d R) (j : S.output.α) :
    ‖multipliedCopy E i (Pi.single a 1) j‖ ≤
      outJetSectionPrice (Fintype.card S.output.α) R B * K := by
  have hB := zero_le_one.trans hconv.one_le
  exact (norm_multipliedCopy_apply_le hconv i hK hm _ j).trans
    (mul_le_of_le_one_right (by unfold outJetSectionPrice; positivity) (sum_D_single_le a))

/-- Sup norm estimate on the parameter space, uniform over jet orders. -/
theorem norm_multipliedCopy_le (hconv : Conversion E B) (i : Fin R) (hK : 0 ≤ K)
    (hm : ∀ μ, JetBound K (copiedMultiplier E i μ)) (q : Param S h d R → ℂ) :
    ‖multipliedCopy E i q‖ ≤ outJetSectionPrice (Fintype.card S.output.α) R B * K *
      (Fintype.card (Coeff h d R) * ‖q‖) := by
  have hB := zero_le_one.trans hconv.one_le
  refine (pi_norm_le_iff_of_nonneg (by unfold outJetSectionPrice; positivity)).mpr fun j => ?_
  refine (norm_multipliedCopy_apply_le hconv i hK hm q j).trans
    (mul_le_mul_of_nonneg_left ?_ (by unfold outJetSectionPrice; positivity))
  calc
    _ ≤ ∑ _e : Coeff h d R, ‖q‖ :=
      Finset.sum_le_sum fun e _ => norm_le_pi_norm q (.inr (.inl e))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end SectionConjecture.LogBound.JointPlan.Centres
