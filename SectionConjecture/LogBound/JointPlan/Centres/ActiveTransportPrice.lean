import SectionConjecture.LogBound.JointPlan.Centres.CorrectionAllowance
import SectionConjecture.LogBound.JointPlan.Centres.BoundedScalarTransport
import SectionConjecture.LogBound.JointPlan.Centres.SplitTransport
import SectionConjecture.LogBound.JointPlan.Centres.FrameAllowance
import SectionConjecture.LogBound.JointPlan.Centres.DisplayBand

/-!
# Transport the split basis at the retained active exponent

TrRank 329–339. The allowance for the common conversion, the two
transport matrices and the dimension factor are paid together. All
estimates concern the actual preliminary restrictions with free output.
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

variable {A : HodgeData (systems W h d R I X O).shape H} {loc : Location A false} {E : Extension loc}
    {Q : BlockBases (systems W h d R I X O)} {Bd : Scales.Band} {B C D T u s : ℝ} {k p w : ℕ}

set_option maxHeartbeats 400000 in
/-- The same constant covers the scalar conversion and the whole
adapted active basis. The exponent s may vary from lift to lift. -/
theorem active_estimates (q : Q.Readings a E) (j : Fin R)
    (full : ∀ r D' i t x n o, scalarVector (W := W) D' i t x n o ∈ Q.scalar.tape r ↔
      polynomialShear E j (Param.mk 0 D' i t x n o) ∈ dormantBox E r)
    (hk : 2 ≤ k) (hadm : Bd.admits u s) (hN : Fintype.card (ListIndex (Systems.shape Z₀)) ≤ k ^ p)
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (hB : B ≤ Real.exp (C * (k : ℝ) ^ s))
    (split : Simultaneous (a.presentation I X O w) false
      (blockMatrix Z₀ Q.moving Q.dormantScalar).tape T)
    (hT : T ≤ Real.exp (D * (k : ℝ) ^ s)) :
    B ≤ Real.exp (frameConstant d R p C D * (k : ℝ) ^ s) ∧
    Simultaneous (a.presentation I X O w) false Q.first.tape
      (Real.exp (frameConstant d R p C D * (k : ℝ) ^ s)) := by
  have common := Bd.admitted_common hadm
  have hs : 1 / 2 ≤ s := by linarith [common.floor]
  obtain ⟨hb, hone, hc⟩ := CorrectionAllowance.at_scale (Systems.shape Z₀) d R hk hs common.height.le
    hN (zero_le_one.trans hconv.one_le) hB hT
  exact ⟨hb, (q.active_simultaneous j full w hone (scalarTransport_entry_le hA hconv j)
    split).mono hc⟩

set_option maxHeartbeats 400000 in
/-- Given the two split polynomial estimates, the common frame now
meets every ordinary entry and adaptation requirement. -/
theorem frames_of_polynomial {μ : W.α → ℝ} {energy : ℝ} {n m : ℕ}
    (q : Q.Readings a E) (j : Fin R)
    (full : ∀ r D' i t x n' o, scalarVector (W := W) D' i t x n' o ∈ Q.scalar.tape r ↔
      polynomialShear E j (Param.mk 0 D' i t x n' o) ∈ dormantBox E r)
    (ranges : Q.Ranges A μ energy b.radius) (cuts : a.basis.MovingCuts μ a.forgotten)
    (hk : 2 ≤ k) (hadm : Bd.admits u s) (hN : Fintype.card (ListIndex (Systems.shape Z₀)) ≤ k ^ p)
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (hB : B ≤ Real.exp (C * (k : ℝ) ^ s))
    (split : Simultaneous (a.presentation I X O w) false
      (blockMatrix Z₀ Q.moving Q.dormantScalar).tape ((k : ℝ) ^ n))
    (dorm : Simultaneous (a.presentation I X O w) false Q.second.tape ((k : ℝ) ^ m)) :
    Q.Frames a w A false μ energy B k s (frameConstant d R p C (2 * (n : ℝ))) m := by
  have hs : 1 / 2 ≤ s := by linarith [(Bd.admitted_common hadm).floor]
  obtain ⟨hb, ha⟩ := q.active_estimates j full hk hadm hN hA hconv hB split
    (CorrectionAllowance.power hk hs n)
  exact ranges.frames cuts hb ha dorm

end SectionConjecture.LogBound.JointPlan.Centres.WireSide.BlockBases.Readings
