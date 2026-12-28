import SectionConjecture.LogBound.JointPlan.Centres.TaylorPlaybackError

/-!
# The ordinary germs tested at the scalar and copy addresses

The finite read may produce a different ordinary germ. Its distance
from the prescribed germ is tested before converting to logarithms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm Equations.Jet
open FactorialColumns (pointValues torusAt)
open Coding.OutputJets
open scoped Alphabet

/-- The finite response, with its factorial restored, reads an ordinary jet
within `η` of the target after clearing by `L`. -/
def ReadsJet {V : FI} (n R K L : ℕ) (y : output V → ℂˣ) (η : ℝ)
    (w : MonomialWeights (output V)) (x : Ambient.Space ℂ (output V) (n + 1)) : Prop :=
  ∃ x' : Ambient.Space ℂ (output V) (n + 1),
    ((R - 1).factorial : Ambient.Space ℂ (output V) (n + 1)) *
      finiteValue (V := V) (Ambient.coord (n + 1) (fun i => (y i).val)) R K w =
      (L : Ambient.Space ℂ (output V) (n + 1)) * x' ∧
    JetBound η (x' - x)

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
  {A : HodgeData (Restriction.systems W h d R I X O).shape H}
  {arc : Bool} (p : Location A arc) (j : Fin R) (y : A.outputVariables.α → ℂˣ)
  (Y : A.outputVariables.α → ℂ) (u f : A.outputVariables.α)

local notation "E₀" => torusAt p tatePeriodUnit y Y u f

/-- Ordinary response to one scalar basis vector, including the ramp. -/
def scalarGerm (b : Bool) (i : twinInputs I X) :
    Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
  ((E₀).ramp j).val * A.includeJet j (physicalJoint p j (pointValues A y)
    (sideInputs W I X O h d R b (Pi.single i 1 : twinInputs I X → ℂ)))

/-- The duplicated polynomial contributes a multiplier only at the first output. -/
def copyGerm (b : Bool) (μ : Request h d) :
    Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
  if b then 0 else displacedMultiplier p j tatePeriodUnit y Y u f μ

/-- Centring the physical scalar response gives the corresponding Taylor column. -/
theorem centredSection_scalarGerm (b : Bool) (i : twinInputs I X) :
    centredSection E₀ j (scalarGerm p j y Y u f b i) =
      scalarTaylor p j tatePeriodUnit y Y u f b (Pi.single i 1 : twinInputs I X → ℂ) := rfl

/-- Centring also respects the zero copy column at the second output. -/
theorem centredSection_copyGerm (b : Bool) (μ : Request h d) :
    centredSection E₀ j (copyGerm p j y Y u f b μ) =
      copyTaylor p j tatePeriodUnit y Y u f b μ := by
  cases b <;> simp [copyGerm, copyTaylor]

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
