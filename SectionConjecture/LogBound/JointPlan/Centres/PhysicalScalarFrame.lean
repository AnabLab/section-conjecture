import SectionConjecture.LogBound.JointPlan.Centres.AlignedLoss
import SectionConjecture.LogBound.JointPlan.Centres.PhysicalScalarError
import SectionConjecture.LogBound.JointPlan.Centres.SampledConversion

/-!
# Transport the sampled scalar tape to the perturbed point

The ideal and displaced frames act on the same tape. The entry error is
uniform over the locations, points and retained orders. The choice of
input scale is made once, before the scale of the retained pair varies.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open PadicSchanuel Encoding EncodingParameters
open MarkedWires Equations.Jet Filter Scales Coding FactorialColumns
open FlagInterpolation (push)
open scoped Alphabet

set_option maxHeartbeats 400000 in
theorem eventually_physical_frame (D : Band) (W I X O : FI) (N h d R : ℕ)
    (hR : 0 < R) (τ : ℂˣ) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ k : ℝ in atTop, ∀ {H : Ranks.Hodge h d R}
      {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}
      (b : Location A arc) (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α) {E : ℝ},
      Nat.card A.outputVariables.α = N → A.jets.EquationSize (k ^ (D.τ₁ / 2)) →
      0 ≤ E → y u = z u → y f = z f →
      y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())) →
      ‖(z u).val‖ ≤ 1 → (z f).val = ((code D true R R k).H : ℂ) →
      pointValues A z = b.point →
      (∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper))) →
      (∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-E)) →
      b.inputScale = A.scales c →
      ∀ (i : Fin R) (Z Y : A.outputVariables.α → ℂ), (∀ j, ‖Z j‖ ≤ k ^ 2) →
      (∀ j, ‖Y j - Z j‖ ≤ Real.exp (-E)) →
      let ideal := torusAt b τ z Z u f
      let actual := torusAt b τ y Y u f
      let C := displacedScalarCorrection b i τ y Y u f
      let F := alignedScalarMatrix ideal actual i C
      push F (centredScalarTape ideal i) = push (liftScalarMatrix C) (splitScalarFrame actual).tape ∧
      ∀ l a, ‖F l a - (splitScalarFrame ideal).mat l a‖ ≤
        Real.exp (-E + 2 * k ^ (D.α + 10 * D.upper + D.τ₁)) := by
  filter_upwards [eventually_scalar_error D N d R hR τ,
    eventually_aligned_error D W I X O h d R ((c : ℝ) ^ R)] with k corr err
  intro H A arc b y z u f E card eqs hE hu hf ht hu' hf' hp hz hd scale i Z Y hZ delta
    ideal actual C F
  have bound (j) : ‖b.inputScale j‖ ≤ (c : ℝ) ^ R := by
    rw [scale]
    exact (A.scales_bound hc j).1
  exact ⟨alignedScalarMatrix_push ideal actual i C (displacedScalarCorrection_pure b i τ y Y u f),
    err ideal actual i C hE hZ delta (corr b y z u f card eqs hE hu hf ht hu' hf' hp hz hd bound i Z Y)⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
