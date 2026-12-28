import SectionConjecture.LogBound.JointPlan.Centres.DuplicateAllowance
import SectionConjecture.LogBound.JointPlan.Centres.MovingBounds
import SectionConjecture.LogBound.JointPlan.Centres.ActiveTransportPrice

/-!
# Both matched-frame estimates at the arithmetic scale

The split scalar frame is charged only for the polynomial size of the
output logarithms. The larger conversion allowance is needed when the
output shear is undone on the active tape.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide.BlockBases.Readings

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet
open CorrectionAllowance (frameConstant)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {b : CentralBand} {a : WireSide W h d R b}

local notation "Z₀" => systems W h d R I X O

variable {A : HodgeData (systems W h d R I X O).shape H} {Q : BlockBases (systems W h d R I X O)}
    {k p l : ℕ} {T : ℝ}

set_option maxHeartbeats 400000 in
/-- A fixed bound T for both moving frames suffices. All register sizes
are controlled by the card of the original list. -/
theorem matched_power {arc : Bool} {loc : Location A arc} {E : Extension loc}
    (q : Q.Readings a E) (w : ℕ) (hk : 2 ≤ k)
    (hN : Fintype.card (ListIndex (Systems.shape Z₀)) ≤ k ^ p)
    (hy : ∀ j, ‖E.output j‖ ≤ (k : ℝ) ^ l)
    (ha : a.MovingSimultaneous Q.moving T) (hd : a.MovingSimultaneous Q.dormantMoving T) :
    Simultaneous (a.presentation I X O w) arc (blockMatrix Z₀ Q.moving Q.dormantScalar).tape
      ((k : ℝ) ^ a.matchedPower p l T) ∧
    Simultaneous (a.presentation I X O w) arc Q.second.tape
      ((k : ℝ) ^ a.matchedPower p l T) := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hO : (Fintype.card O.α : ℝ) ≤ (k : ℝ) ^ p := by
    have ho : Fintype.card O.α ≤ k ^ p := (register_card_le_list (Systems.shape Z₀)).2.2.trans hN
    exact_mod_cast ho
  let B := (k : ℝ) ^ matchedInputPower R p l T
  have hB : 0 ≤ B := (zero_le_one.trans (one_le_pow₀ hk₁))
  have hs : (splitScalarFrame E).Bounded B := by
    have bound := splitScalarFrame_bounded_pow E hk hO hy
    have hle : (k : ℝ) ^ ((p + 1 + (l + 1)) * (2 * R - 1)) ≤ B :=
      pow_le_pow_right₀ hk₁ (le_max_right _ _)
    exact fun i j => ⟨(bound i j).1.trans hle, (bound i j).2.trans hle⟩
  have hT : T ≤ B := le_matchedInputPower R p l T hk
  have pay := a.duplicatePrice_power l T hk hN
  exact ⟨(q.matched_first w hB hs (ha.mono hT)).mono pay,
    (q.matched_second w hB hs (hd.mono hT)).mono pay⟩

variable {loc : Location A false} {E : Extension loc} {Bd : Scales.Band}
    {μ : W.α → ℝ} {energy u s B C : ℝ} {w : ℕ}

set_option maxHeartbeats 400000 in
/-- Install the polynomial bounds in the active transport estimate.
The dormant exponent and the active constant are now explicit. -/
theorem frames_of_matched (q : Q.Readings a E) (j : Fin R)
    (full : ∀ r D i t x n o, scalarVector (W := W) D i t x n o ∈ Q.scalar.tape r ↔
      polynomialShear E j (Param.mk 0 D i t x n o) ∈ dormantBox E r)
    (ranges : Q.Ranges A μ energy b.radius) (cuts : a.basis.MovingCuts μ a.forgotten)
    (hk : 2 ≤ k) (hadm : Bd.admits u s)
    (hN : Fintype.card (ListIndex (Systems.shape Z₀)) ≤ k ^ p)
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (hB : B ≤ Real.exp (C * (k : ℝ) ^ s))
    (hy : ∀ i, ‖E.output i‖ ≤ (k : ℝ) ^ l)
    (ha : a.MovingSimultaneous Q.moving T) (hd : a.MovingSimultaneous Q.dormantMoving T) :
    Q.Frames a w A false μ energy B k s
      (frameConstant d R p C (2 * (a.matchedPower p l T : ℝ))) (a.matchedPower p l T) := by
  obtain ⟨first, second⟩ := q.matched_power w hk hN hy ha hd
  exact q.frames_of_polynomial j full ranges cuts hk hadm hN hA hconv hB first second

end SectionConjecture.LogBound.JointPlan.Centres.WireSide.BlockBases.Readings
