import SectionConjecture.LogBound.JointPlan.Centres.BoundedCopy
import SectionConjecture.LogBound.JointPlan.Centres.BoundedEffect
import SectionConjecture.LogBound.JointPlan.Centres.BoundedMultiplier
import SectionConjecture.LogBound.JointPlan.Centres.PolynomialShear

/-!
# Entry bounds for the full polynomial correction

The long scalar list is inserted with P = 0. On this list the ordinary
minor test and the conversion bound control both terms of the correction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {b : Location A false} {E : Extension b} {B : ℝ}
    {Bd : Scales.Band} {k : ℝ}

set_option maxHeartbeats 400000 in
/-- The point monomials and positive time powers occupy disjoint output slots.
Every coefficient outside these two lists vanishes. -/
theorem HodgeData.norm_jetCoeff_includeJet_le (A : HodgeData S H) (i : Fin R)
    (x : Ambient.Joint A.jets.pointVariables.α i.val) :
    ‖jetCoeff _ _ (A.includeJet i x)‖ ≤ ‖jointCoeff _ _ x‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
  let s : A.jets.pointVariables.α → A.outputVariables.α := fun j => A.outputCoordinates (.inl j)
  by_cases hp : ∃ u : A.jets.pointVariables.α →₀ ℕ, u.mapDomain s = m.val
  · obtain ⟨u, hu⟩ := hp
    have hd := m.prop
    rw [← hu, Finsupp.degree_mapDomain] at hd
    let v : Low A.jets.pointVariables.α (i.val + 1) := ⟨u, hd⟩
    have he : (⟨v.val.mapDomain s, by rw [Finsupp.degree_mapDomain]; exact v.prop⟩ :
        Low A.outputVariables.α (i.val + 1)) = m := Subtype.ext hu
    rw [← he, A.jetCoeff_includeJet_point i x v]
    exact (norm_le_pi_norm (jetCoeff _ _ x.1) v).trans (norm_fst_le (jointCoeff _ _ x))
  by_cases ht : ∃ j : Fin i.val,
      Finsupp.single (A.outputCoordinates (.inr ())) (j.val + 1) = m.val
  · obtain ⟨j, hj⟩ := ht
    have he : (⟨Finsupp.single (A.outputCoordinates (.inr ())) (j.val + 1),
        by rw [Finsupp.degree_single]; omega⟩ : Low A.outputVariables.α (i.val + 1)) = m :=
      Subtype.ext hj
    rw [← he, A.jetCoeff_includeJet_time i x j]
    exact (norm_le_pi_norm x.2 j).trans (norm_snd_le (jointCoeff _ _ x))
  obtain ⟨x, τ⟩ := x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ x
  have hp' : (rename s p).coeff m.val = 0 :=
    coeff_rename_eq_zero s p _ fun u hu => (hp ⟨u, hu⟩).elim
  rw [A.includeJet_proj, jetCoeff_proj, coeff_add_apply, hp', zero_add, coeff_sum_apply,
    Finset.sum_eq_zero, norm_zero]
  · exact norm_nonneg _
  · intro j _
    have hj : Finsupp.single (A.outputCoordinates (.inr ())) (j.val + 1) ≠ m.val :=
      fun he => ht ⟨j, he⟩
    rw [coeff_smul_apply, X_pow_eq_monomial, coeff_monomial_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hj), smul_zero]

/-- The part left after cancelling the output term in the scalar equation. -/
theorem jetBound_scalarStepMap_sub_outJet
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (i : Fin R) (q : Param S h d R → ℂ)
    (hP : Param.P q = 0) (hq : ‖q‖ ≤ 1) :
    JetBound (Fintype.card S.output.α * (B * commonEffectPrice (Fintype.card S.equations.α)
      (Fintype.card S.inputs.α) R B (Real.exp (k ^ (Bd.α + 10 * Bd.upper)))))
      (scalarStepMap E i q - outJet E i q) := by
  have hB := zero_le_one.trans hconv.one_le
  have hN : (Fintype.card (Low A.outputVariables.α (i.val + 1)) : ℝ) ≤
      Fintype.card S.output.α := by exact_mod_cast Outputs.card_low_le_output A i
  rw [scalarStepMap, LinearMap.add_apply, add_sub_cancel_left]
  change JetBound _ ((E.ramp i).val * A.includeJet i (b.effectL i q))
  apply jetBound_of_norm_le
  refine (norm_jetCoeff_mul_le _ _).trans ?_
  exact mul_le_mul hN (mul_le_mul (norm_jetCoeff_le_of_jetBound hB (hconv.ramp i).1)
    ((A.norm_jetCoeff_includeJet_le i _).trans (norm_jointCoeff_effect_le hA hconv i q hP hq))
    (norm_nonneg _) hB) (by positivity) (Nat.cast_nonneg _)

/-- A uniform price in terms of the register sizes, order, degree, conversion
bound B, and ordinary bound K. -/
def polynomialCorrectionPrice (S : MarkedWires.Shape) (d R : ℕ) (B K : ℝ) : ℝ :=
  outJetSectionPrice (Fintype.card S.output.α) R B *
    (Fintype.card S.output.α * (B * commonEffectPrice (Fintype.card S.equations.α)
      (Fintype.card S.inputs.α) R B K) + copiedMultiplierPrice (Fintype.card S.output.α) d B K)

open Classical in
set_option maxHeartbeats 400000 in
/-- Entrywise bound on precisely the columns used by the scalar frame. -/
theorem polynomialCorrection_entry_le
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (i : Fin R) (a : Param S h d R)
    (hP : Param.P (Pi.single a 1 : Param S h d R → ℂ) = 0) (j : S.output.α) :
    ‖polynomialCorrection E i (Pi.single a 1) j‖ ≤
      polynomialCorrectionPrice S d R B (Real.exp (k ^ (Bd.α + 10 * Bd.upper))) := by
  have hB := zero_le_one.trans hconv.one_le
  have hq : ‖(Pi.single a 1 : Param S h d R → ℂ)‖ ≤ 1 := by
    rw [Pi.norm_single, norm_one]
  have hy := jetBound_scalarStepMap_sub_outJet hA hconv i _ hP hq
  rw [polynomialCorrection, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Pi.add_apply, polynomialCorrectionPrice, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact outJetSection_entry_le hconv i
      (by unfold commonEffectPrice commonInputPrice; positivity) hy j
  · exact multipliedCopy_entry_le hconv i (by unfold copiedMultiplierPrice; positivity)
      (jetBound_copiedMultiplier_of_ordinaryAt hA hconv i) a j

end
end SectionConjecture.LogBound.JointPlan.Centres
