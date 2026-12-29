import SectionConjecture.LogBound.CorrectionSlots.PhysicalSupport
import SectionConjecture.LogBound.CorrectionSlots.PlaybackRates
import SectionConjecture.LogBound.CorrectionSlots.RampEnvelope

/-!
# Degree and decay on the corrected physical table

The table keeps the original order of the output coordinates. Only the
stationary terms require a budget for the point values. The shutter terms
use the two switch degrees of the table and omit the point coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction PhysicalRatios
open PhysicalTape (rampCharge slotBudget slotBudget_nonneg)
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
  (A : Table ι q b T W d hR sel v anchor a B m c k E x)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))
local notation "r₀" => PhysicalTape.combined (common V B k R)
  (extra V B k c R (PhysicalRatios.degree (V := V) R (-1)))
  (extra V B k c R (PhysicalRatios.degree (V := V) R (difference q.fixed)))

/-- A uniform cap on the physical rates bounds the total degree of every
monomial at this step, including the corrected equation columns. -/
theorem playback_degree (step : Bool) {M : ℝ} (hk : 1 ≤ k)
    (cap : ∀ j, r₀ step j ≤ M) :
    ∀ u ∈ Shape.support S₀ (A.physical.step step),
      (u.degree : ℝ) ≤ Fintype.card (output V) * ((⌈k ^ (4 * B.upper)⌉₊ : ℝ) * M) := by
  have hcap : ∀ j, A.rates step j ≤ M := fun j => cap (A.tape.coord.symm j)
  have hM := (A.nonneg (zero_le_one.trans hk) step A.tape.rampIndex).trans
    (hcap A.tape.rampIndex)
  exact fun _ hu => A.bounds.playback_degree step hM hcap hu

set_option maxHeartbeats 400000 in
/-- At any prescribed ramp depth, including the deep starting value,
reserve half the exponent for each unit of positive ramp degree. -/
theorem playback_decay_of_height (step : Bool) (y : output V → ℂ) {C H : ℝ}
    (hk : 1 ≤ k) (hC : 1 ≤ C)
    (fixedCharge : rampCharge (.inr 2) (common V B k R) (slotBudget V B k C true) ≤ H / 2)
    (shutterCharge : rampCharge (.inr 2) (r₀ step) (slotBudget V B k C false) ≤ H / 2)
    (fixedSlots : ∀ j : output V, j ≠ .inr 2 → ‖y j‖ ≤ Real.exp (slotBudget V B k C true j))
    (shutterSlots : ∀ j : output V, j ≠ .inr 2 → (∀ i : V.α, j ≠ .inl (.inl i)) →
      ‖y j‖ ≤ Real.exp (slotBudget V B k C false j))
    (small : ‖y (.inr 2)‖ ≤ Real.exp (-H)) :
    ∀ u ∈ Shape.support S₀ (A.physical.step step),
      0 < u (.inr 2) ∧ ‖monoEval u y‖ ≤ Real.exp (-(H / 2 * u (.inr 2))) := by
  have room {r : ℝ} (hr : r ≤ H / 2) :
      ‖y (.inr 2)‖ ≤ Real.exp (-(H / 2 + r)) := by
    refine small.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    linarith only [hr]
  have decay := A.bounds.playback_decay step y (H / 2)
    (slotBudget V B k C true) (slotBudget V B k C false)
    (slotBudget_nonneg V B hk hC true) (slotBudget_nonneg V B hk hC false)
  simp only [PhysicalTape.rampIndex, PhysicalTape.rates, A.point_position, A.coord] at decay
  exact fun _ hu => decay fixedSlots shutterSlots (room fixedCharge) (room shutterCharge) hu

/-- If each of the two charges uses at most half the ramp exponent,
the other half gives decay per unit of positive ramp degree. -/
theorem playback_decay (step : Bool) (y : output V → ℂ) {C s : ℝ}
    (hk : 1 ≤ k) (hC : 1 ≤ C)
    (fixedCharge : rampCharge (.inr 2) (common V B k R) (slotBudget V B k C true) ≤ k ^ s / 2)
    (shutterCharge : rampCharge (.inr 2) (r₀ step) (slotBudget V B k C false) ≤ k ^ s / 2)
    (fixedSlots : ∀ j : output V, j ≠ .inr 2 → ‖y j‖ ≤ Real.exp (slotBudget V B k C true j))
    (shutterSlots : ∀ j : output V, j ≠ .inr 2 → (∀ i : V.α, j ≠ .inl (.inl i)) →
      ‖y j‖ ≤ Real.exp (slotBudget V B k C false j))
    (small : ‖y (.inr 2)‖ ≤ Real.exp (-(k ^ s))) :
    ∀ u ∈ Shape.support S₀ (A.physical.step step),
      0 < u (.inr 2) ∧ ‖monoEval u y‖ ≤ Real.exp (-(k ^ s / 2 * u (.inr 2))) := by
  exact A.playback_decay_of_height step y hk hC fixedCharge shutterCharge fixedSlots
    shutterSlots small

end SectionConjecture.LogBound.Coding.SmallColumns.Table
