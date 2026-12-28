import SectionConjecture.LogBound.JointPlan.Centres.ScalarPairModel
import SectionConjecture.LogBound.PolynomialCopies.ColumnLifts

/-!
# The target Taylor lift in the pinned polynomial model

Use the full marked output log at the displaced location. The first
output receives the independent duplicate and the equation slots.
Both outputs receive the shared inputs, each from its own register.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Matrix Restriction PolynomialCopies
open Equations.Jet
open FactorialColumns (pointValues torusAt)
open FlagInterpolation (push)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}

local notation "L" => LongScalar (Restriction.systems W h d R I X O)

abbrev twinInputs (I X : FI) := I.α ⊕ Bool × (Unit ⊕ X.α ⊕ X.α)

/-- Select the scalar entries that actually feed one of the outputs. -/
def sideInputs (W I X O : FI) (h d R : ℕ) (b : Bool) :
    (twinInputs I X → ℂ) →ₗ[ℂ] (LongScalar (Restriction.systems W h d R I X O) → ℂ) where
  toFun v := scalarVector (W := W) 0 (if b then 0 else fun j => v (.inl j))
    (v (.inr (b, .inl ()))) (fun j => v (.inr (b, .inr (.inl j))))
    (fun j => v (.inr (b, .inr (.inr j)))) 0
  map_add' v w := by
    funext j
    rcases j with ((j | j) | ⟨⟩ | j | j | j) <;> cases b
    all_goals first | rfl | exact (zero_add (0 : ℂ)).symm
  map_smul' c v := by
    funext j
    rcases j with ((j | j) | ⟨⟩ | j | j | j) <;> cases b
    all_goals first | rfl | exact (smul_zero c : c • (0 : ℂ) = 0).symm

variable (p : Location A arc) (j : Fin R) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (Y : A.outputVariables.α → ℂ) (u f : A.outputVariables.α)

local notation "E₀" => torusAt p τ y Y u f

/-- The centred polynomial representative of a jet. -/
def centredSection {p : Location A arc} (E : Extension p) (j : Fin R) :
    Ambient.Space ℂ A.outputVariables.α (j.val + 1) →ₗ[ℂ] MvPolynomial A.outputVariables.α ℂ :=
  Outputs.outL A ∘ₗ centredOut A E.output ∘ₗ outJetSection E j

theorem centredSection_low {p : Location A arc} (E : Extension p) (j : Fin R)
    (z : Ambient.Space ℂ A.outputVariables.α (j.val + 1)) :
    (centredSection E j z).totalDegree < R := by
  change (Extension.out A (centredOut A E.output (outJetSection E j z))).totalDegree < R
  rw [out_centredOut]
  exact ((Extension.totalDegree_shift_le _ _).trans (totalDegree_outJetSection E j z)).trans_lt j.isLt

/-- The equation and ordinary contributions at one of the two outputs. -/
def scalarTaylor (b : Bool) :
    (twinInputs I X → ℂ) →ₗ[ℂ] MvPolynomial A.outputVariables.α ℂ :=
  centredSection E₀ j ∘ₗ LinearMap.mulLeft ℂ ((E₀).ramp j).val ∘ₗ A.includeJetL j ∘ₗ
    physicalJoint p j (pointValues A y) ∘ₗ sideInputs W I X O h d R b

/-- The duplicate acts only on the first output. -/
def copyTaylor (b : Bool) (μ : Request h d) : MvPolynomial A.outputVariables.α ℂ :=
  if b then 0 else centredSection E₀ j (displacedMultiplier p j τ y Y u f μ)

theorem scalarTaylor_low (b : Bool) (v : twinInputs I X → ℂ) :
    (scalarTaylor p j τ y Y u f b v).totalDegree < R := by
  rw [scalarTaylor, LinearMap.comp_apply]
  exact centredSection_low _ _ _

theorem copyTaylor_low (b : Bool) (μ : Request h d) :
    (copyTaylor p j τ y Y u f b μ).totalDegree < R := by
  cases b
  · exact centredSection_low _ _ _
  · change (0 : MvPolynomial A.outputVariables.α ℂ).totalDegree < R
    rw [totalDegree_zero]
    exact A.order_pos

private theorem scalarTaylor_read (D : Coeff h d R → ℂ) (i : I.α → ℂ)
    (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (b : Bool) :
    let v := scalarVector (W := W) (O := O) (if b then 0 else D) (if b then 0 else i)
      (t b) (x b) (n b) 0
    Outputs.readPoly A (scalarTaylor p j τ y Y u f b (pairInputs i t x n)) =
      centredOut A (E₀).output (outJetSection E₀ j
        (((E₀).ramp j).val * A.includeJet j (physicalJoint p j (pointValues A y) v))) := by
  intro v
  let w := sideInputs W I X O h d R b (pairInputs i t x n)
  have eq : physicalJoint p j (pointValues A y) w = physicalJoint p j (pointValues A y) v := by
    change physicalJoint p j (pointValues A y)
      (scalarVector (W := W) (O := O) 0 (if b then 0 else i) (t b) (x b) (n b) 0) = _
    unfold v
    rw [physicalJoint_vector, physicalJoint_vector]
  change Outputs.readPoly A (Extension.out A (centredOut A (E₀).output (outJetSection E₀ j
    (((E₀).ramp j).val * A.includeJet j (physicalJoint p j (pointValues A y) w))))) = _
  rw [Outputs.readPoly_out, eq]

private theorem copyTaylor_read (D : Coeff h d R → ℂ) (i : I.α → ℂ)
    (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (b : Bool) (μ : Request h d) :
    let v := scalarVector (W := W) (O := O) (if b then 0 else D) (if b then 0 else i)
      (t b) (x b) (n b) 0
    copyTaylor p j τ y Y u f b μ * rename A.endpointSlot (fromCoeffs (copyInputs D μ)) =
      centredSection E₀ j (displacedMultiplier p j τ y Y u f μ) *
        endpointPolynomial A μ (scalarIn v) := by
  intro v
  rw [copyInputs_poly]
  change _ = _ * rename A.endpointSlot (Extension.row (if b then 0 else D) μ)
  cases b
  · rfl
  · simp [copyTaylor, Extension.row, Centres.polynomial]

set_option maxHeartbeats 400000 in
theorem pairCorrection_taylor (D : Coeff h d R → ℂ) (i : I.α → ℂ)
    (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (b : Bool) :
    pairCorrection E₀ (displacedScalarCorrection p j τ y Y u f) D i t x n b =
      Outputs.readPoly A (scalarTaylor p j τ y Y u f b (pairInputs i t x n) +
        ∑ μ, copyTaylor p j τ y Y u f b μ * rename A.endpointSlot (fromCoeffs (copyInputs D μ))) := by
  rw [pairCorrection, centredScalarCorrection, LinearMap.comp_apply, LinearMap.comp_apply,
    displacedScalarCorrection_apply, centred_scalarJetLift, physicalJoint_recentred, map_add,
    map_sum, scalarTaylor_read p j τ y Y u f D i t x n b]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [copyTaylor_read p j τ y Y u f D i t x n b μ] <;> rfl

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
