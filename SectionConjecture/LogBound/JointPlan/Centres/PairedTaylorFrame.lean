import SectionConjecture.LogBound.JointPlan.Centres.PhysicalTaylorPair

/-!
# The displaced Taylor filtration in the arithmetic wire layout

The prescribed response gives a low lift of the same pinned shape as
the arithmetic code. Its two readings are the active scalar flag and
its restriction to the short list. Setting the lift to zero gives the
two dormant readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Matrix Restriction PolynomialCopies
open FactorialColumns (torusAt)
open FlagInterpolation (push std)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool}
    (p : Location A arc) (j : Fin R) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (Y : A.outputVariables.α → ℂ) (u f : A.outputVariables.α)
    (hR : 1 < R) (a : Fin h)

local notation "S₀" => scalarShape A hR a
local notation "T₀" => model (scalarShape A hR a) hR a (Request h d)
local notation "E₀" => torusAt p τ y Y u f

/-- Target lift, with each copied column in its first derivative slot. -/
def taylorLifts : (T₀).Lifts ℂ :=
  columnLifts S₀ hR a (scalarTaylor p j τ y Y u f) (copyTaylor p j τ y Y u f)

theorem taylorLifts_low : (T₀).Low (taylorLifts p j τ y Y u f hR a) :=
  columnLifts_low S₀ hR a (scalarTaylor p j τ y Y u f) (copyTaylor p j τ y Y u f)
    (fun b l => scalarTaylor_low p j τ y Y u f b (Pi.single l 1))
    (copyTaylor_low p j τ y Y u f)

set_option maxHeartbeats 400000 in
theorem taylorLifts_pairCross :
    PairCross E₀ hR a (taylorLifts p j τ y Y u f hR a)
      (displacedScalarCorrection p j τ y Y u f) := by
  intro D i t x n b l
  rw [taylorLifts, columnLifts_cross S₀ hR a (scalarTaylor p j τ y Y u f)
    (copyTaylor p j τ y Y u f) (pairInputs i t x n) (copyInputs D) (pairSlot A b l),
    pairCorrection_taylor p j τ y Y u f D i t x n b, Outputs.readPoly_apply] <;> rfl

/-- Both equalities are on arbitrary independent scalar inputs and every
integer level. For the full physical frame take j.val + 1 = R. -/
theorem paired_taylor_mem (D : Coeff h d R → ℂ) (i : I.α → ℂ)
    (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (o : Bool → O.α → ℂ) (k : ℤ) :
    let z := entries S₀ hR a (pairInputs i t x n) (copyInputs D) (pairOutputs A hR a o)
    let C := displacedScalarCorrection p j τ y Y u f
    (z ∈ modelTape S₀ hR a Y (taylorLifts p j τ y Y u f hR a) k ↔
      scalarPairAt (push (liftScalarMatrix C) (splitScalarFrame E₀).tape) k D i t x n o) ∧
    (z ∈ push ((T₀).trans Y).val (std fun l => ((T₀).idx l : ℤ)) k ↔
      scalarPairAt (splitScalarFrame E₀).tape k D i t x n o) := by
  exact ⟨paired_model_mem E₀ hR a D i t x n o _ (taylorLifts_low p j τ y Y u f hR a) _
      (displacedScalarCorrection_pure p j τ y Y u f) (taylorLifts_pairCross p j τ y Y u f hR a) k,
    paired_translation_mem E₀ hR a D i t x n o k⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
