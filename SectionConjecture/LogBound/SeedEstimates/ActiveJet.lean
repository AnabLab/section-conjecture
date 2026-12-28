import SectionConjecture.LogBound.PeriodFlags.ChartDerivatives
import SectionConjecture.LogBound.PeriodFlags.RelativeRowTaylor
import SectionConjecture.LogBound.SeedEstimates.HorizontalRows
import SectionConjecture.LogBound.SeedEstimates.JetRowsAt

/-!
# Reading the active jet at a marked centre

The chart coordinates determine the derivations throughout the
coefficient field. A horizontal lift in the two polynomial frames then
identifies the covariant rows with the relative logarithm equations.
The scalar comparison at the centre is needed only at order zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push)
open PeriodFlags Matrix MvPowerSeries JointPlan.Centres Equations.Jet

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)
    {B : Type} [CommRing B] [Algebra ℚ B] {W : MarkedWires.Shape}
    {L : Ranks.Hodge h d R} {A : HodgeData W L} {arc : Bool} {b : Location A arc}
    (E : Extension b)

variable (σ : K →+* B) (ι : MvPowerSeries (Fin h) ℂ →+* B) (Δ : Fin h → _root_.Derivation ℚ B B)
    (hι : ∀ j x, Δ j (ι x) = ι (jetPartial j x)) (inj : Function.Injective ι)
    (ρ : D.A →+* MvPowerSeries (Fin h) ℂ) (reg : ∀ a, ι (ρ a) = σ (D.val a))
    (y : Fin h → ℂ) (hy : ∀ j, ρ (c.entry (.inl j)) = C (y j) + X j)
    (τ : ℂˣ) (Z U : Fin h → MvPowerSeries (Fin h) ℂ)
    (P : Request h d → ℂ) (Q : Coeff h d R → ℂ)

variable (flat : ∀ j, Δ j ∘ (ι ∘ (relativeColumn b.inversePeriods τ Z U P Q)) +
    (conn S d R (S.δ j)).map σ *ᵥ (ι ∘ (relativeColumn b.inversePeriods τ Z U P Q)) = 0)

include hι inj reg hy flat

set_option maxHeartbeats 400000 in
/-- Only the images of the two lists of coordinate generators are
tested at this order, before imposing any equation on the output. -/
theorem active_row (i : Fin R)
    (hZ : ∀ j, logJet i (Z j) = b.log i j)
    (hU : ∀ j, logJet i (τ⁻¹.val • U j) = E.inputChange i (Ambient.coord (i.val + 1) E.endpoint j)) :
    (rowsAt c.entry i).map (constantCoeff.comp ρ) *ᵥ (constantCoeff ∘ (relativeColumn b.inversePeriods τ Z U P Q)) = 0 ↔
      E.matchesRows i P Q := by
  have coord (j : Fin h) : σ (S.y j) = ι (C (y j) + X j) := by
    rw [← hy, reg, c.value]
    rfl
  have hσ := S.deriv_series σ ι Δ hι y coord
  exact (c.horizontal_test σ ι Δ hσ hι inj ρ reg (relativeColumn b.inversePeriods τ Z U P Q) flat i).trans
    (matchesRows_iff_logJet E i τ Z U P Q hZ hU).symm

set_option maxHeartbeats 400000 in
/-- The complete active membership test, also beyond the two ends
of the list. The input is the actual Betti vector. -/
theorem active_flag (g : GL (PeriodFlags.Ix h d R) ℂ)
    (atCentre : (g⁻¹).val *ᵥ Sum.elim P Q = constantCoeff ∘ (relativeColumn b.inversePeriods τ Z U P Q))
    (hZ : ∀ i j, logJet i (Z j) = b.log i j)
    (hU : ∀ i j, logJet i (τ⁻¹.val • U j) = E.inputChange i (Ambient.coord (i.val + 1) E.endpoint j))
    (k : ℤ) :
    Sum.elim P Q ∈ push g.val (c.target (constantCoeff.comp ρ)) (k - R) ↔
      E.movingActive k P Q := by
  rw [c.mem_push, atCentre, Extension.movingActive]
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · exact c.active_row E σ ι Δ hι inj ρ reg y hy τ Z U P Q flat i (hZ i) (hU i)
  · constructor
    · intro eq
      exact ⟨funext fun j => congrFun eq (.inl j), funext fun j => congrFun eq (.inr j)⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      cases i <;> rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
