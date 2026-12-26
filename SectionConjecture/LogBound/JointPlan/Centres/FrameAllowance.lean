import SectionConjecture.LogBound.JointPlan.Centres.PairedBounds
import SectionConjecture.LogBound.JointPlan.Centres.ScalarAllowance

/-!
# The scalar conversion on the common frame

Trrank 185–227 and 268–287. Use the larger of the two exponential
constants for the common basis and its scalar conversion. The dormant
bound and the two adapted bases stay unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires

/-- Retain both adaptations when increasing the bound for a basis
and its inverse. -/
theorem Simultaneous.mono {S : Shape} {K : Region} {h d R : ℕ} {L : FI}
    {a : Central S K h d} {e : Presentation a L R} {arc : Bool}
    {F : Tape ℂ (ListIndex S)} {B D : ℝ} (t : Simultaneous e arc F B) (hBD : B ≤ D) :
    Simultaneous e arc F D := by
  obtain ⟨r, M, showM, bound, ker, rows⟩ := t
  exact ⟨r, M, showM, fun i j => ⟨(bound i j).1.trans hBD, (bound i j).2.trans hBD⟩,
    ker, rows⟩

namespace WireSide.BlockBases

open Restriction (systems)
open FactorialColumns (allowanceConstant torusAt torusAt_allowance)

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand} {H : Ranks.Hodge h d R}
  {A : HodgeData (systems W h d R I X O).shape H}
  {k n w a : ℕ} {s C C₀ K energy D : ℝ} {c : WireSide W h d R b}
  {μ : W.α → ℝ} {Q : BlockBases (systems W h d R I X O)}

/-- Increase the active constant on either side of the paired comparison. -/
theorem Frames.mono_constant {arc : Bool} {C' : ℝ}
    (t : Q.Frames c w A arc μ energy D k s C n) (hC : C ≤ C') :
    Q.Frames c w A arc μ energy D k s C' n := by
  have h : Real.exp (C * (k : ℝ) ^ s) ≤ Real.exp (C' * (k : ℝ) ^ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact ⟨t.cuts, t.marker, t.active, t.dormant, t.conversion.trans h, t.first.mono h, t.second⟩

/-- Install the conversion allowance for the sampled common extension.
The same enlarged constant is available on the arc by `Frames.mono_constant`. -/
theorem Frames.torusAt_conversion (t : Q.Frames c w A false μ energy D k s C n)
    (p : Location A false) (τ : ℂˣ) (z : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ) (u j : A.outputVariables.α)
    (ha : 0 < a) (hp : p.inputScale = A.scales a)
    (haK : (a : ℝ) ≤ K) (ht : unitBound K τ) (hz : ∀ i, unitBound K (z i))
    (hj : 1 ≤ ‖(z j).val‖) (htime : ‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K)
    (houtput : ∀ i, ‖L i‖ ≤ K) (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (hK : K ≤ Real.exp (C₀ * (k : ℝ) ^ s)) :
    ∃ B : ℝ, Conversion (torusAt p τ z L u j) B ∧
      Q.Frames c w A false μ energy B k s (max C (allowanceConstant A.outputVariables.α R C₀)) n := by
  obtain ⟨B, hb, hB⟩ :=
    torusAt_allowance p τ z L u j ha hp haK ht hz hj htime houtput hk hs hK
  let C₁ := allowanceConstant A.outputVariables.α R C₀
  refine ⟨B, hb, (t.mono_constant (le_max_left C C₁)).withAllowance (hB.trans ?_)⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right C C₁)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end WireSide.BlockBases
end SectionConjecture.LogBound.JointPlan.Centres
