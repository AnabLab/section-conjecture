import SectionConjecture.LogBound.JointPlan.Centres.MultipliedCopy
import SectionConjecture.LogBound.JointPlan.Centres.ShearCriterion
import SectionConjecture.LogBound.JointPlan.Centres.ScalarFrame

/-!
# The scalar basis with the full polynomial product on the copied inputs

The degree-zero inputs use the section directly. For a polynomial input
only the multiplier is truncated. The linear shear on parameters thus
has a specified value even on vectors outside the graph of matching.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet
open scoped Alphabet

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {b : Location A arc} (E : Extension b) (i : Fin R)

/-- The correction uses the ordinary input coefficients, with the moving
polynomial set to zero when the scalar list is inserted. -/
def polynomialCorrection : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ) :=
  outJetSection E i ∘ₗ (scalarStepMap E i - outJet E i) + multipliedCopy E i

theorem polynomialCorrection_pure (o : S.output.α → ℂ) :
    polynomialCorrection E i (Param.pure o) = 0 := by
  have e : scalarStepMap E i (Param.pure o) = outJet E i (Param.pure o) :=
    scalarStepMap_eq_outJet E i rfl rfl rfl rfl rfl
  rw [polynomialCorrection, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    e, sub_self, map_zero, multipliedCopy_pure, add_zero]

/-- Fix the full output correction once and for all. -/
def polynomialShear : (Param S h d R → ℂ) ≃ₗ[ℂ] (Param S h d R → ℂ) :=
  Param.outputShear (polynomialCorrection E i) (polynomialCorrection_pure E i)

namespace Extension

variable (b : Location A arc) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)

local notation "T" => ofTorus b τ y L u

theorem ofTorus_polynomialCorrection (q : Param S h d R → ℂ) :
    outJet T i (Param.pure (polynomialCorrection T i q)) =
      (scalarStepMap T i + copiedRowJet T i) q - outJet T i q := by
  rw [polynomialCorrection, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    map_add, map_add, outJet_outJetSection, ofTorus_multipliedCopy, LinearMap.add_apply]
  abel

end Extension

namespace WireSide

variable {W I X O : FI}
    {B : HodgeData (systems W h d R I X O).shape H} (b : Location B arc)
    (τ : ℂˣ) (y : B.outputVariables.α → ℂˣ) (L : B.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ B.outputVariables.α (i.val + 1))ˣ)

local notation "T" => Extension.ofTorus b τ y L u

set_option maxHeartbeats 400000 in
/-- One adapted scalar basis, with the prescribed off-graph flag as well
as the membership test on the graph at every level. -/
theorem polynomial_scalar_frame
    (down : ∀ i j : Fin R, i < j → ∀ q : Param (systems W h d R I X O).shape h d R → ℂ,
      Param.P q = 0 → (scalarStepMap T j + copiedRowJet T j) q = 0 →
        (scalarStepMap T i + copiedRowJet T i) q = 0)
    (j : Fin R) (hj : j.val + 1 = R) :
    ∃ C : BlockFrame (LongScalar (systems W h d R I X O)),
      (∀ k D i t x n o, scalarVector (W := W) D i t x n o ∈ C.tape k ↔
        polynomialShear T j (Param.mk 0 D i t x n o) ∈ dormantBox T k) ∧
      ∀ k P D i t x n o, (T).movingActive k P D →
        (scalarVector (W := W) D i t x n o ∈ C.tape k ↔ (T).scalarActive k P D i t x n o) := by
  obtain ⟨C, hc⟩ := scalar_frame_of_equiv T (polynomialShear T j)
  have test := scalarShear_of_top T down (polynomialCorrection T j)
    (polynomialCorrection_pure T j) j hj
      (fun q _ => Extension.ofTorus_polynomialCorrection j b τ y L u q)
  exact ⟨C, hc, fun k P D i t x n o hm =>
    (hc k D i t x n o).trans (test k P D i t x n o hm).symm⟩

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
