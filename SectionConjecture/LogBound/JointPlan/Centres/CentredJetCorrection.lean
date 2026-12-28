import SectionConjecture.LogBound.JointPlan.Centres.CentredSection
import SectionConjecture.LogBound.JointPlan.Centres.AlignedScalar

/-!
# The correction error from the two sorts of multiplier jets

At a centred standard vector, the input polynomial multiplying the
copied multiplier is independent of the centre. Thus the entry error
is bounded by the sum of the error in the constant-input contribution
and the error in the copied multipliers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction Equations.Jet MvPolynomial
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H}
    {arc arc' : Bool} {p : Location A arc} {p' : Location A arc'}
    (E : Extension p) (E' : Extension p') (i : Fin R)

local notation "L" => LongScalar (systems W h d R I X O)

/-- The input centring exactly cancels the output translation on the
assigned endpoint variables. -/
theorem shift_endpointPolynomial_recentred (v : L → ℂ) (μ : Request h d) :
    Extension.shift E.output
      (endpointPolynomial A μ (scalarIn (scalarRecentre A (-E.endpoint) (-E.output) v))) =
      endpointPolynomial A μ (scalarIn v) := by
  change Extension.shift E.output (rename A.endpointSlot
      (Extension.row (centredCoeff (-E.endpoint) (v ∘ copySlot)) μ)) =
    rename A.endpointSlot (Extension.row (v ∘ copySlot) μ)
  rw [Extension.shift_endpoint, row_centredCoeff]
  apply congrArg (rename A.endpointSlot)
  simpa only [neg_neg] using Extension.shift_neg_shift (-E.endpoint)
    (Extension.row (v ∘ copySlot) μ)

/-- Use any ordinary multiplier jets on the independent scalar list. -/
def scalarJetLift (v : L → ℂ) (x : Ambient.Space ℂ A.outputVariables.α (i.val + 1))
    (y : Request h d → Ambient.Space ℂ A.outputVariables.α (i.val + 1)) : O.α → ℂ :=
  outJetSection E i x + ∑ μ : Request h d, Outputs.readPoly A
    (Extension.out A (outJetSection E i (y μ)) * endpointPolynomial A μ (scalarIn v))

theorem scalarCorrectionMap_jet (v : L → ℂ) :
    scalarCorrectionMap E i v =
      scalarJetLift E i v ((scalarStepMap E i - outJet E i) (scalarIn v)) (copiedMultiplier E i) := by
  simp only [scalarCorrectionMap, polynomialCorrection, LinearMap.comp_apply, LinearMap.add_apply,
    multipliedCopy, LinearMap.sum_apply, LinearMap.mulLeft_apply, scalarJetLift]

theorem centred_scalarJetLift (v : L → ℂ) (x : Ambient.Space ℂ A.outputVariables.α (i.val + 1))
    (y : Request h d → Ambient.Space ℂ A.outputVariables.α (i.val + 1)) :
    centredOut A E.output
      (scalarJetLift E i (scalarRecentre A (-E.endpoint) (-E.output) v) x y) =
    centredOut A E.output (outJetSection E i x) +
      ∑ μ : Request h d, Outputs.readPoly A
        (Extension.out A (centredOut A E.output (outJetSection E i (y μ))) *
          endpointPolynomial A μ (scalarIn v)) := by
  rw [scalarJetLift, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [centredOut_section_mul E i _ _ (endpointPolynomial_degree A μ _),
    shift_endpointPolynomial_recentred]

private theorem sum_copy_single_le (a : L) :
    (∑ e : Coeff h d R, ‖Param.D (scalarIn (Pi.single a 1)) e‖) ≤ 1 := by
  change (∑ e : Coeff h d R, ‖(Pi.single a 1 : L → ℂ) (copySlot e)‖) ≤ 1
  rcases a with ((a | a) | ⟨⟩ | a | a | a)
  · rw [Finset.sum_eq_single a]
    · simp [copySlot]
    · intro u _ hu
      simp [copySlot, Pi.single_apply, hu]
    · simp
  all_goals simp [copySlot, Pi.single_apply]

set_option maxHeartbeats 400000 in
private theorem centred_copy_sum_diff {η : ℝ} (hη : 0 ≤ η)
    (o o' : Request h d → O.α → ℂ) (diff : ∀ μ, ‖o' μ - o μ‖ ≤ η) (a : L) (l : O.α) :
    ‖(∑ μ : Request h d, Outputs.readPoly A
        (Extension.out A (o' μ) * endpointPolynomial A μ (scalarIn (Pi.single a 1)))) l -
      (∑ μ : Request h d, Outputs.readPoly A
        (Extension.out A (o μ) * endpointPolynomial A μ (scalarIn (Pi.single a 1)))) l‖ ≤ η := by
  let q := scalarIn (W := W) (h := h) (d := d) (R := R) (O := O) (I := I) (X := X)
    (Pi.single a (1 : ℂ))
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ η * ∑ e : Coeff h d R, ‖Param.D q e‖ := by
      rw [Fintype.sum_prod_type (fun e : Coeff h d R => ‖Param.D q e‖), Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      have eq : Outputs.readPoly A (Extension.out A (o' μ) * endpointPolynomial A μ q) l -
          Outputs.readPoly A (Extension.out A (o μ) * endpointPolynomial A μ q) l =
          Outputs.readPoly A (Extension.out A (o' μ - o μ) * endpointPolynomial A μ q) l := by
        rw [Extension.out_sub, sub_mul, map_sub, Pi.sub_apply]
      rw [eq]
      exact (Outputs.norm_readPoly_mul_endpoint_le A (o' μ - o μ) μ q l).trans
        (mul_le_mul_of_nonneg_right (diff μ) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    _ ≤ η := mul_le_of_le_one_right hη (sum_copy_single_le a)

set_option maxHeartbeats 400000 in
/-- These are the errors needed in `alignedScalarMatrix_entry_sub_le`.
The two bounds are taken in the logarithmic ambient jets. Neither the
absolute size of the corrections nor their ranks enter. -/
theorem centredScalarCorrection_entry_of_jets (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (a : L) (x' : Ambient.Space ℂ A.outputVariables.α (i.val + 1))
    (y' : Request h d → Ambient.Space ℂ A.outputVariables.α (i.val + 1))
    {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (actual : C (scalarRecentre A (-E'.endpoint) (-E'.output) (Pi.single a 1)) =
      scalarJetLift E' i (scalarRecentre A (-E'.endpoint) (-E'.output) (Pi.single a 1)) x' y')
    (dx : JetBound η ((E'.outputChange i).symm x' -
      (E.outputChange i).symm ((scalarStepMap E i - outJet E i)
        (scalarIn (scalarRecentre A (-E.endpoint) (-E.output) (Pi.single a 1))))))
    (dy : ∀ μ, JetBound ξ ((E'.outputChange i).symm (y' μ) -
      (E.outputChange i).symm (copiedMultiplier E i μ))) (l : O.α) :
    ‖centredScalarCorrection E' C (Pi.single a 1) l -
      centredScalarCorrection E (scalarCorrectionMap E i) (Pi.single a 1) l‖ ≤ η + ξ := by
  simp only [centredScalarCorrection, LinearMap.comp_apply]
  rw [actual, scalarCorrectionMap_jet, centred_scalarJetLift, centred_scalarJetLift,
    Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have b := centredOut_outJetSection_diff E E' i hη dx
    simpa only [Pi.sub_apply] using (pi_norm_le_iff_of_nonneg hη).mp b l
  · exact centred_copy_sum_diff (A := A) hξ _ _
      (fun μ => centredOut_outJetSection_diff E E' i hξ (dy μ)) a l

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
