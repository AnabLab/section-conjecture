import SectionConjecture.LogBound.JointPlan.Centres.PairedTaylorFrame

/-!
# A common nonzero scalar on both output registers

The finite read carries a fixed clearing integer and the inverse Tate
period to the power R. Apply this same factor to the two original
output registers. No input coefficient or weight changes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Matrix Restriction PolynomialCopies
open FactorialColumns (torusAt)
open FlagInterpolation (push std push_one)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool}
    {p : Location A arc} (E : Extension p) (hR : 1 < R) (a : Fin h)

local notation "L" => LongScalar (systems W h d R I X O)
local notation "S₀" => scalarShape A hR a
local notation "T₀" => model (scalarShape A hR a) hR a (Request h d)

variable (c : ℂ) (F : (model (scalarShape A hR a) hR a (Request h d)).Lifts ℂ)
    (C : (LongScalar (systems W h d R I X O) → ℂ) →ₗ[ℂ] (O.α → ℂ))

theorem pairCorrection_smul (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ)
    (x n : Bool → X.α → ℂ) (b : Bool) :
    pairCorrection E (c • C) D i t x n b = c • pairCorrection E C D i t x n b := by
  simp only [pairCorrection, centredScalarCorrection, LinearMap.comp_apply,
    LinearMap.smul_apply, map_smul]

theorem pairCross_smul (hF : PairCross E hR a F C) : PairCross E hR a (c • F) (c • C) := by
  intro D i t x n b l
  rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, hF D i t x n b l,
    pairCorrection_smul, Pi.smul_apply]

variable (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ)
    (x n : Bool → X.α → ℂ) (o : Bool → O.α → ℂ)

set_option maxHeartbeats 400000 in
theorem paired_scaled_mem (hc : c ≠ 0) (low : (T₀).Low F)
    (kill : ∀ u, C (scalarPure u) = 0) (cross : PairCross E hR a F C) (k : ℤ) :
    entries S₀ hR a (pairInputs i t x n) (copyInputs D) (pairOutputs A hR a (c • o)) ∈
      modelTape S₀ hR a E.output (c • F) k ↔
    scalarPairAt (push (liftScalarMatrix C) (splitScalarFrame E).tape) k D i t x n o := by
  have kill' (z) : (c • C) (scalarPure z) = 0 := by
    rw [LinearMap.smul_apply, kill, smul_zero]
  have low' : (T₀).Low (c • F) := fun b l =>
    (totalDegree_smul_le c (F b l)).trans_lt (low b l)
  rw [paired_model_mem E hR a D i t x n (c • o) _ low' _ kill' (pairCross_smul E hR a c F C cross),
    scalarPairAt_mem E D i t x n (c • o) _ kill', scalarPairAt_mem E D i t x n o C kill]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun b => forall_congr' fun l => forall_congr' fun _ => ?_
  rw [Pi.smul_apply, map_smul, Pi.smul_apply, pairCorrection_smul, Pi.smul_apply, ← smul_add]
  simp only [smul_eq_mul, mul_eq_zero, hc, false_or]

theorem paired_scaled_translation_mem (hc : c ≠ 0) (k : ℤ) :
    entries S₀ hR a (pairInputs i t x n) (copyInputs D) (pairOutputs A hR a (c • o)) ∈
      push ((T₀).trans E.output).val (std fun l => ((T₀).idx l : ℤ)) k ↔
    scalarPairAt (splitScalarFrame E).tape k D i t x n o := by
  have no : PairCross E hR a 0 0 := by
    intro D' i' t' x' n' b l
    simp [pairCorrection, centredScalarCorrection]
  have eq := paired_scaled_mem E hR a c 0 0 D i t x n o hc (T₀).low_zero (fun _ => rfl) no k
  simpa only [smul_zero, modelTape, Shape.model_zero, liftScalarMatrix_zero, push_one] using eq

variable (p : Location A arc) (j : Fin R) (y : A.outputVariables.α → ℂˣ)
    (Y : A.outputVariables.α → ℂ) (u f : A.outputVariables.α)

/-- The normalized Taylor operator is used at both lifts of the logarithmic
output registers. The same scaling works on the dormant tape. -/
theorem paired_taylor_scaled (hc : c ≠ 0) (k : ℤ) :
    let z := entries S₀ hR a (pairInputs i t x n) (copyInputs D) (pairOutputs A hR a (c • o))
    let C := displacedScalarCorrection p j tatePeriodUnit y Y u f
    let E := torusAt p tatePeriodUnit y Y u f
    let F := taylorLifts p j tatePeriodUnit y Y u f hR a
    (z ∈ modelTape S₀ hR a Y (c • F) k ↔
      scalarPairAt (push (liftScalarMatrix C) (splitScalarFrame E).tape) k D i t x n o) ∧
    (z ∈ push ((T₀).trans Y).val (std fun l => ((T₀).idx l : ℤ)) k ↔
      scalarPairAt (splitScalarFrame E).tape k D i t x n o) := by
  let E' := torusAt p tatePeriodUnit y Y u f
  exact ⟨paired_scaled_mem E' hR a c _ _ D i t x n o hc
      (taylorLifts_low p j tatePeriodUnit y Y u f hR a)
      (displacedScalarCorrection_pure p j tatePeriodUnit y Y u f)
      (taylorLifts_pairCross p j tatePeriodUnit y Y u f hR a) k,
    paired_scaled_translation_mem E' hR a c D i t x n o hc k⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
