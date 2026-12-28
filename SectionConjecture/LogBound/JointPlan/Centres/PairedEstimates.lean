import SectionConjecture.LogBound.JointPlan.Centres.MatchedAllowance
import SectionConjecture.LogBound.JointPlan.Centres.OutputInverses
import SectionConjecture.LogBound.SeedEstimates.WindowBlocks

/-!
# One quantitative estimate for both members of the pair

Choose the exponent before choosing the lift. The split common frame
pays for both moving blocks, the size of the scalar list and the output
logarithms. Transport back costs an exponential factor on the common
active tape only. The arc uses the moving bound and an orthonormal
scalar frame for each of its tapes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet
open CorrectionAllowance (frameConstant)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    {J : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape J}
    {Q Q' : BlockBases (systems W h d R I X O)} {main : Location A false}
    {E : Extension main} {B : Scales.Band} {k p l w n : ℕ} {s C T K u : ℝ}

/-- An active constant large enough for the polynomial arc price as well. -/
def pairConstant (d R p n : ℕ) (C : ℝ) : ℝ :=
  max (frameConstant d R p C (2 * (n : ℝ))) (2 * (n : ℝ))

theorem arc_estimates (a : WireSide W h d R b) (p : ℕ) (C : ℝ) (w : ℕ)
    (hk : 2 ≤ k) (hs : 1 / 2 ≤ s) (hT : 1 ≤ T) (pay : T ≤ (k : ℝ) ^ n)
    (ha : a.MovingSimultaneous Q.moving T) (hd : a.MovingSimultaneous Q.dormantMoving T) :
    Q.Estimates a true w k s (pairConstant d R p n C) n := by
  have ht : T ≤ Real.exp (pairConstant d R p n C * (k : ℝ) ^ s) :=
    pay.trans ((CorrectionAllowance.power hk hs n).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
  exact ⟨(a.arc_simultaneous w hT ha Q.scalar).mono ht,
    (a.arc_simultaneous w hT hd Q.dormantScalar).mono pay⟩

set_option maxHeartbeats 400000 in
/-- All dependence on the common and arc windows enters through T.
In particular no conversion bound at the arc is required. -/
theorem BlockBases.Readings.paired_estimates {a : WireSide W h d R b}
    (q : Q.Readings a E) (a' : WireSide W h d R b) (j : Fin R) (w : ℕ)
    (full : ∀ r D i t x m o, scalarVector (W := W) D i t x m o ∈ Q.scalar.tape r ↔
      polynomialShear E j (Param.mk 0 D i t x m o) ∈ dormantBox E r)
    {μ : W.α → ℝ} {energy : ℝ} (ranges : Q.Ranges A μ energy b.radius)
    (cuts : a.basis.MovingCuts μ a.forgotten) (hk : 2 ≤ k) (hadm : B.admits u s)
    (hN : Fintype.card (ListIndex (systems W h d R I X O).shape) ≤ k ^ p)
    (hA : OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (conv : Conversion E K) (hK : K ≤ Real.exp (C * (k : ℝ) ^ s))
    (hy : ∀ i, ‖E.output i‖ ≤ (k : ℝ) ^ l)
    (hT : 1 ≤ T) (ha : a.MovingSimultaneous Q.moving T)
    (hd : a.MovingSimultaneous Q.dormantMoving T)
    (ha' : a'.MovingSimultaneous Q'.moving T) (hd' : a'.MovingSimultaneous Q'.dormantMoving T) :
    let m := a.matchedPower p l T
    let D := pairConstant d R p m C
    Conversion E (Real.exp (D * (k : ℝ) ^ s)) ∧
      Q.Estimates a false w k s D m ∧ Q'.Estimates a' true w k s D m := by
  intro m D
  have frames := q.frames_of_matched (w := w) j full ranges cuts hk hadm hN hA conv hK hy ha hd
  have mainBound := frames.mono_constant (C' := D) (le_max_left _ _)
  have hs : 1 / 2 ≤ s := by linarith [(B.admitted_common hadm).floor]
  exact ⟨conv.mono mainBound.conversion, ⟨mainBound.first, mainBound.second⟩,
    a'.arc_estimates p C w hk hs hT (a.le_matchedPower p l T hk) ha' hd'⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
