import SectionConjecture.LogBound.JointPlan.Centres.JointSampledColumns
import SectionConjecture.LogBound.SeedEstimates.TorusBlock

/-!
# The sampled comparison on a nominated pair of records

Take the last jet once, using the scalar tapes of the matched block.
At either endpoint the remaining inputs are the two moving comparisons
for the raw blocks of that nomination.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open FactorialColumns MarkedWires Restriction
open FlagInterpolation (push Tape)
open PolynomialCopies (entries modelTape)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {J : Ranks.Hodge h d R}
    {A : HodgeData (Restriction.systems W h d R I X O).shape J} {side : Bool}
    {M : Matrices W I X O h d R}

set_option maxHeartbeats 400000 in
/-- Both comparisons and both evaluations on the prescribed ambient
tapes, using the same physical point and logarithmic displacement. -/
def ReadRecordAt (p : Location A side) (j : Fin R)
    (y : A.outputVariables.α → ℂˣ) (Y : A.outputVariables.α → ℂ)
    (u f : A.outputVariables.α) (hR : 1 < R) (anchor : Fin h) (scale : ℂ)
    (k x : ℝ) (M : Matrices W I X O h d R) (P Q : Tape ℂ W.α) : Prop :=
    let E' := torusAt p tatePeriodUnit y Y u f
    let shift := displacedScalarCorrection p j tatePeriodUnit y Y u f
    let system := Restriction.systems W h d R I X O
    let first := ambientTape system P (push (liftScalarMatrix shift) (splitScalarFrame E').tape)
    let second := ambientTape system Q (splitScalarFrame E').tape
    PaidColumns (1 + 4 * (2 * R - 1)) k x M.first.tape first ∧
    PaidColumns (1 + 4 * (2 * R - 1)) k x M.second.tape second ∧
    ∀ (l : ℤ) (w : W.α → ℂ) (D : Coeff h d R → ℂ) (i : I.α → ℂ)
      (t : Bool → ℂ) (r s : Bool → X.α → ℂ) (o : Bool → O.α → ℂ),
      let S := scalarShape A hR anchor
      let v := entries S hR anchor (pairInputs i t r s) (copyInputs D)
        (pairOutputs A hR anchor (scale • o))
      let lifts := taylorLifts p j tatePeriodUnit y Y u f hR anchor
      (ambientPairAt first l w D i t r s o ↔
        w ∈ P l ∧ v ∈ modelTape S hR anchor (I := Request h d) Y (scale • lifts) l) ∧
      (ambientPairAt second l w D i t r s o ↔
        w ∈ Q l ∧ v ∈ translationTape (PolynomialCopies.model S hR anchor (Request h d)) Y l)

set_option maxHeartbeats 400000 in
/-- The raw record is fixed before the new moving tapes. The paid
changes and both tests use exactly the same pair of ambient tapes. -/
def SampledRecordAt (p : Location A side) (j : Fin R)
    (y : A.outputVariables.α → ℂˣ) (Y : A.outputVariables.α → ℂ)
    (u f : A.outputVariables.α) (hR : 1 < R) (anchor : Fin h) (scale : ℂ)
    (k x C K : ℝ) (raw : RawBlocks M) : Prop :=
  ∀ {δ : ℝ}, δ ≤ C * Real.exp (-x) →
    ∀ (P Q : Tape ℂ W.α),
    MovingColumns raw.activeMoving P δ K → MovingColumns raw.dormantMoving Q δ K →
    ReadRecordAt (A := A) p j y Y u f hR anchor scale k x M P Q

/-- Identify the ideal extension before changing the moving blocks. -/
theorem SampledDisplayAt.record {p : Location A side} {E : Extension p} {j : Fin R}
    {y z : A.outputVariables.α → ℂˣ} {Y Z : A.outputVariables.α → ℂ}
    {u f : A.outputVariables.α} {hR : 1 < R} {anchor : Fin h} {scale : ℂ}
    {k x C K : ℝ}
    (display : SampledDisplayAt (A := A) p j y z Y Z u f hR anchor scale k x C K)
    (raw : RawBlocks M) (ideal : E = torusAt p tatePeriodUnit z Z u f)
    (active : push (splitScalarFrame E).mat (centredScalarTape E j) = raw.activeScalar)
    (dormant : (splitScalarFrame E).tape = raw.dormantScalar) :
    SampledRecordAt (A := A) p j y Y u f hR anchor scale k x C K raw := by
  subst E
  intro δ small P Q ma md
  exact display small raw P Q ma md active dormant

end SectionConjecture.LogBound.JointPlan.Centres.WireSide

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction WireSide
open FactorialColumns (torusAt)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    {c a : WireSide W h d R b} {B : Scales.Band} {energy C : ℝ}
    {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {v : ℕ → K →+* ℂ} {w u : ℕ → ℕ} {σ : ℕ → ℝ} {n i : ℕ}
    {H : Ranks.Hodge h d R}

set_option maxHeartbeats 400000 in
/-- Choose the jet before either physical reading. Use the two extension
equalities of the held readings and the display comparisons at this jet.
The bounds for the two moving comparisons can be supplied separately. -/
theorem BlockInput.Matches.sampled_records
    {s : BlockInput c a B energy v w u σ C n H I X O i}
    {z : LiftMatrices W I X O h d R} {t : z.Nomination c a B energy (w i) (u i)}
    (match₀ : s.Matches z t) (full : s.ScalarTapes) :
    ∃ j : Fin R, j.val + 1 = R ∧
    ∀ {yb zb ya za : s.data.outputVariables.α → ℂˣ}
      {Yb Zb Ya Za : s.data.outputVariables.α → ℂ} {ramp fac : s.data.outputVariables.α}
      {hR : 1 < R} {anchor : Fin h} {scale : ℂ} {k xb xa Cb Ca Kb Ka : ℝ},
      s.F = torusAt s.main tatePeriodUnit zb Zb ramp fac →
      s.G = torusAt s.arc tatePeriodUnit za Za ramp fac →
      SampledDisplayAt (A := s.data) s.main j yb zb Yb Zb ramp fac hR anchor scale k xb Cb Kb →
      SampledDisplayAt (A := s.data) s.arc j ya za Ya Za ramp fac hR anchor scale k xa Ca Ka →
      SampledRecordAt (A := s.data) s.main j yb Yb ramp fac hR anchor scale k xb Cb Kb t.common ∧
      SampledRecordAt (A := s.data) s.arc j ya Ya ramp fac hR anchor scale k xa Ca Ka t.arc := by
  obtain ⟨j, last, active, dormant, active', dormant'⟩ := match₀.scalar_tapes full
  refine ⟨j, last, ?_⟩
  intro yb zb ya za Yb Zb Ya Za ramp fac hR anchor scale k xb xa Cb Ca Kb Ka
    common arc left right
  exact ⟨left.record t.common common active dormant, right.record t.arc arc active' dormant'⟩

end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
