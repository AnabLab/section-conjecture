import SectionConjecture.LogBound.JointPlan.Centres.PhysicalSlotJets
import SectionConjecture.LogBound.JointPlan.Centres.DisplacedScalar

/-!
# Match the cleared input list and the duplicated Lie multipliers

The clearing factor applies to every positive point monomial. Positive
powers of time use the original time coordinate, which is assumed to
agree with the sampled centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open Equations.Jet MvPolynomial Coding Coding.OutputJets Coding.SmallColumns

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {arc : Bool}
    {K : Type} [Field K] (σ : K →+* ℂ) {T W : FI} {a : HodgeData S H}
    {ι : a.jets.equationGenerators.α ↪ T.α} (p : Location (onColumns T W a ι) arc)
    (j : Fin R) (y : output a.jets.pointVariables → ℂˣ)

local notation "A₀" => onColumns T W a ι
local notation "V₀" => JetData.pointVariables (HodgeData.jets a)
local notation "z₀" => (fun i => Units.val (y i))

set_option maxHeartbeats 400000 in
/-- The last jet retains every input time power since all exponents are below `R`. -/
theorem onSlots_input (last : j.val + 1 = R) (ht : (y (.inr 0)).val = p.theta)
    (m : ℕ) (hs : p.inputScale = (A₀).scales m) (i : ScalarInputs (V₀).α R) :
    onSlots σ z₀ (j.val + 1) (MvPolynomial.map (algebraMap ℤ K) (input (V := V₀) (scale m) i)) =
      (A₀).includeJet j (p.displacedInput j i (pointValues A₀ y)) := by
  have sm (l : ℕ) (x : Ambient.Joint (V₀).α j.val) :
      (A₀).includeJet j ((l : ℂ) • x) = l * (A₀).includeJet j x := by
    change (A₀).includeJetL j ((l : ℂ) • x) = l * (A₀).includeJetL j x
    refine (map_smul ((A₀).includeJetL j) (l : ℂ) x).trans ?_
    refine (Algebra.smul_def (l : ℂ) ((A₀).includeJetL j x)).trans ?_
    rw [map_natCast]
  have hi : (A₀).jets.inputColumns i = i := rfl
  rw [onSlots_integral]
  erw [input_eval (V := V₀) (scale m) i, Location.displacedInput, hs, HodgeData.scales, hi, sm]
  apply congrArg (fun x : Ambient.Space ℂ (output V₀) (j.val + 1) => (scale m i) * x)
  rcases i with i | i
  · change monoEval i.val (jetLetters (V := V₀) z₀ (j.val + 1) ∘ some) =
      (A₀).includeJet j (JetArc.polynomialColumn (pointValues A₀ y) (monomial i.val 1))
    erw [includeJet_pointPolynomial a j T W ι y, aeval_monomial, map_one, one_mul]
    rfl
  · change (Ambient.coord (j.val + 1) z₀ (.inr 0)) ^ (i.val + 1) =
      (A₀).includeJet j (JetArc.timePower (V₀).α j.val p.theta (i.val + 1))
    have hk : i.val + 1 < j.val + 1 := by omega
    erw [HodgeData.includeJet_timePower A₀ j p.theta (i.val + 1) hk, Ambient.coord, ht]
    rfl

/-- Restoring the ramp gives the multiplier of the duplicated Lie column. -/
theorem onSlots_copy (Y : output V₀ → ℂ) (μ : Request h d) :
    (rampAt y (.inr 2) (.inr 5) R (j.val + 1)).val *
      onSlots σ z₀ (j.val + 1)
        (MvPolynomial.map (algebraMap ℤ K) (lie (V := V₀)
          (fun i => a.jets.torusAndLie (.inr i)) μ)) =
      WireSide.displacedMultiplier p j tatePeriodUnit y Y (.inr 2) (.inr 5) μ := by
  erw [onSlots_lie a j σ T W ι y]
  rfl

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
