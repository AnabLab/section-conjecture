import SectionConjecture.LogBound.JointPlan.Centres.CentredJetCorrection
import SectionConjecture.LogBound.JointPlan.Centres.LogTaylorColumns

/-!
# Scalar corrections at the displaced point

The auxiliary time columns are held fixed. In the point columns we
evaluate the original polynomials, including the marked Lie monomials,
at the displaced arithmetic centre. This requires no new horizontal
logarithm or arc substitution at that centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Equations.Jet MvPolynomial FactorialColumns
open scoped Alphabet

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {arc : Bool}

namespace Location

variable {S : Shape} {A : HodgeData S H} (b : Location A arc)

def displacedInput (i : Fin R) (j : S.inputs.α) (pt : A.jets.pointVariables.α → ℂ) :
    Ambient.Joint A.jets.pointVariables.α i.val :=
  b.inputScale j • match A.jets.inputColumns j with
  | .inl m => JetArc.polynomialColumn pt (monomial m.val 1)
  | .inr q => JetArc.timePower A.jets.pointVariables.α i.val b.theta (q.val + 1)

theorem displacedEquation_point (i : Fin R) (j : S.equations.α) :
    b.displacedEquation i j b.point = b.equation i j := by
  apply sub_eq_zero.mp
  rw [displacedEquation_sub, sub_self] <;> rfl

theorem displacedInput_point (i : Fin R) (j : S.inputs.α) :
    b.displacedInput i j b.point = b.input i j := by
  unfold displacedInput input
  cases A.jets.inputColumns j <;> rfl

end Location

namespace WireSide

variable {W I X O : FI} {A : HodgeData (Restriction.systems W h d R I X O).shape H}
    (b : Location A arc) (i : Fin R)

local notation "L" => LongScalar (Restriction.systems W h d R I X O)

/-- Contributions of the constant inputs, before multiplication by the ramp.
The copy and the output are treated separately. -/
def physicalColumn (pt : A.jets.pointVariables.α → ℂ) :
    L → Ambient.Joint A.jets.pointVariables.α i.val
  | .inl (.inl _) => 0
  | .inl (.inr j) => b.displacedEquation i j pt
  | .inr (.inl _) => JetArc.constantColumn A.jets.pointVariables.α i.val 1
  | .inr (.inr (.inl j)) => b.displacedInput i j pt
  | .inr (.inr (.inr (.inl j))) => b.negative i j
  | .inr (.inr (.inr (.inr _))) => 0

def physicalJoint (pt : A.jets.pointVariables.α → ℂ) :
    (L → ℂ) →ₗ[ℂ] Ambient.Joint A.jets.pointVariables.α i.val :=
  Fintype.linearCombination ℂ (physicalColumn b i pt)

set_option maxHeartbeats 400000 in
theorem physicalJoint_vector (pt : A.jets.pointVariables.α → ℂ)
    (D : Coeff h d R → ℂ) (g : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    physicalJoint b i pt (scalarVector (W := W) D g t x n o) =
      (∑ j, g j • b.displacedEquation i j pt) +
        JetArc.constantColumn A.jets.pointVariables.α i.val t +
        ∑ j, (x j • b.displacedInput i j pt + n j • b.negative i j) := by
  rw [physicalJoint, Fintype.linearCombination_apply, constantColumn_eq t]
  change (∑ a : (Coeff h d R ⊕ I.α) ⊕ Unit ⊕ X.α ⊕ X.α ⊕ O.α,
    scalarVector (W := W) D g t x n o a • physicalColumn b i pt a) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, scalarVector,
    physicalColumn, smul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_add_distrib, add_assoc]
  rfl

theorem physicalJoint_recentred (pt : A.jets.pointVariables.α → ℂ) (z : Fin h → ℂ)
    (y : A.outputVariables.α → ℂ) (v : L → ℂ) :
    physicalJoint b i pt (scalarRecentre A z y v) = physicalJoint b i pt v := by
  obtain ⟨D, g, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [scalarRecentre_vector, physicalJoint_vector, physicalJoint_vector]

theorem physicalJoint_single (pt : A.jets.pointVariables.α → ℂ) (a : L) :
    physicalJoint b i pt (Pi.single a 1) = physicalColumn b i pt a := by
  rw [physicalJoint, Fintype.linearCombination_apply_single, one_smul]

theorem physicalJoint_pure (pt : A.jets.pointVariables.α → ℂ) (o : O.α → ℂ) :
    physicalJoint b i pt (scalarPure o) = 0 := by
  change physicalJoint b i pt (scalarVector (W := W) 0 0 0 0 0 o) = _
  rw [physicalJoint_vector, constantColumn_eq 0]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

theorem physicalJoint_point (v : L → ℂ) :
    b.effectL i (scalarIn v) = physicalJoint b i b.point v := by
  obtain ⟨D, g, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [scalarIn_vector, physicalJoint_vector]
  change b.effect i 0 g t x n = _
  have hz : JetArc.pointColumn (n := i.val)
      (aeval (b.relative i).argument (Centres.polynomial (0 : Request h d → ℂ))) = 0 := by
    simp [Centres.polynomial, JetArc.pointColumn]
  simp only [Location.effect, hz, zero_add, Location.displacedEquation_point,
    Location.displacedInput_point]

variable (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ) (Y : A.outputVariables.α → ℂ)
    (u f : A.outputVariables.α)

local notation "T" => torusAt b τ y Y u f

/-- Ordinary jets of the actual marked Lie multipliers with the common ramp. -/
def displacedMultiplier (μ : Request h d) : Ambient.Space ℂ A.outputVariables.α (i.val + 1) :=
  ((T).ramp i).val * A.includeJet i
    (JetArc.polynomialColumn (pointValues A y) (liePolynomial A μ))

theorem displacedMultiplier_log (μ : Request h d) :
    ((T).outputChange i).symm (displacedMultiplier b i τ y Y u f μ) =
      logTaylor i.val τ y (sharedPolynomial A u f (liePolynomial A μ)) :=
  normalizedJoint_polynomial A i τ y u f (liePolynomial A μ)

theorem idealScalar_log (a : L) :
    ((T).outputChange i).symm ((scalarStepMap T i - outJet T i)
      (scalarIn (scalarRecentre A (-(T).endpoint) (-(T).output) (Pi.single a 1)))) =
      normalizedJoint A i τ y u f (physicalColumn b i b.point a) := by
  rw [scalarStepMap, add_sub_cancel_left, LinearMap.comp_apply, LinearMap.comp_apply,
    physicalJoint_point, physicalJoint_recentred, physicalJoint_single] <;> rfl

/-- Use the usual section on the displaced jets and multiply by the
full endpoint polynomial, including terms above the truncation order. -/
def displacedScalarCorrection : (L → ℂ) →ₗ[ℂ] (O.α → ℂ) :=
  outJetSection T i ∘ₗ LinearMap.mulLeft ℂ ((T).ramp i).val ∘ₗ A.includeJetL i ∘ₗ
    physicalJoint b i (pointValues A y) +
  ∑ μ : Request h d, Outputs.readPoly A ∘ₗ
    LinearMap.mulLeft ℂ (Extension.out A
      (outJetSection T i (displacedMultiplier b i τ y Y u f μ))) ∘ₗ endpointPolynomial A μ ∘ₗ scalarIn

theorem displacedScalarCorrection_apply (v : L → ℂ) :
    displacedScalarCorrection b i τ y Y u f v =
      scalarJetLift T i v (((T).ramp i).val * A.includeJet i
        (physicalJoint b i (pointValues A y) v)) (displacedMultiplier b i τ y Y u f) := by
  simp only [displacedScalarCorrection, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.mulLeft_apply, scalarJetLift] <;> rfl

theorem displacedScalarCorrection_pure (o : O.α → ℂ) :
    displacedScalarCorrection b i τ y Y u f (scalarPure o) = 0 := by
  have hz (μ : Request h d) : endpointPolynomial A μ (Param.pure o) = 0 := by
    change rename A.endpointSlot (Extension.row (0 : Coeff h d R → ℂ) μ) = 0
    simp [Extension.row, Centres.polynomial]
  simp only [displacedScalarCorrection, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, physicalJoint_pure, scalarIn_pure, hz, map_zero,
    Finset.sum_const_zero, add_zero]

/-- At the ideal point the polynomial formula recovers the prescribed
correction on all scalar vectors, even away from the matching graph. -/
theorem displacedScalarCorrection_ideal (hp : pointValues A y = b.point) :
    displacedScalarCorrection b i τ y Y u f = scalarCorrectionMap T i := by
  have hm : displacedMultiplier b i τ y Y u f = copiedMultiplier T i := by
    funext μ
    apply ((T).outputChange i).symm.injective
    rw [displacedMultiplier_log, logTaylor_copiedMultiplier i τ y u f b Y hp]
  apply LinearMap.ext
  intro v
  rw [displacedScalarCorrection_apply, scalarCorrectionMap_jet, hm, hp,
    ← physicalJoint_point, scalarStepMap, add_sub_cancel_left] <;> rfl

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
