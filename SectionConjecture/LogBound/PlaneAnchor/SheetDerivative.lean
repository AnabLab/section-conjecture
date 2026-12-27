import SectionConjecture.LogBound.PlaneAnchor.StripRay
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The plot derivative on a chosen sheet

Step C2.12 of the plan on issue #2721. A plot supplies the derivative of its own periods. The
marks of the chosen sheet lie over the same points but may jump. On a small ball both period
matrices are continuous, so one constant rational matrix compares them, and left multiplication by
it carries the derivative over to the sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Matrix Filter Topology
open scoped KaehlerDifferential Matrix.Norms.Elementwise

/-- Near zero the sheet periods are the plot periods multiplied on the left by one constant
matrix. -/
private theorem SheetDerivative.exists_constant {J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : Panel 2 J n) (change : MarkedStrip.ConstantChanges V) (t s : ℂ → J.Mark)
    (P : ℂ → Matrix n n ℂ)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), J.loc (s z) = J.loc (t z) ∧ (V.P (s z)).val = P z ∧
      ContinuousAt P z ∧ ContinuousAt (fun u => (V.P (t u)).val) z) :
    ∃ C : Matrix n n ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), P z = C * (V.P (t z)).val := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp near
  let D := Metric.ball (0 : ℂ) r
  have : ConnectedSpace D := isConnected_iff_connectedSpace.mp (Metric.isConnected_ball hr)
  have ct : ContinuousOn (fun z => (V.P (t z)).val) D :=
    fun z hz => (h z hz).2.2.2.continuousWithinAt
  have cP : ContinuousOn P D := fun z hz => (h z hz).2.2.1.continuousWithinAt
  have cs : Continuous (fun z : D => (V.P (s z)).val) :=
    cP.domRestrict.congr fun z => (h z z.property).2.1.symm
  obtain ⟨B, hB⟩ := change (fun z : D => t z) (fun z => s z)
    (fun z => (h z z.property).1.symm) ct.domRestrict cs
  refine ⟨(GeneralLinearGroup.map (algebraMap ℚ ℂ) B).val, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  have eq := V.P_eq (t z) (s z) (h z hz).1.symm
  rw [hB ⟨z, hz⟩] at eq
  rw [← (h z hz).2.1, eq, Units.val_mul]

/-- Compute the derivative of the period on the sheet selected by the
local expansion. Its marks may be discontinuous. A lifted plot with
the same location and continuous periods suffices. -/
theorem sheet_derivative {J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : Panel 2 J n) (ω : Matrix n n Ω[J.A⁄ℚ]) (fits : V.Fits ω)
    (change : MarkedStrip.ConstantChanges V)
    (p : Plot J) (s : ℂ → J.Mark)
    (P : ℂ → Matrix n n ℂ)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), J.loc (s z) = J.loc (p.pt z) ∧ (V.P (s z)).val = P z ∧
      ContinuousAt P z ∧ ContinuousAt (fun u => (V.P (p.pt u)).val) z) :
    ∀ i j, HasDerivAt (fun z => P z i j) ((P 0 * ω.map p.hit) i j) 0 := by
  intro i j
  obtain ⟨C, hC⟩ := SheetDerivative.exists_constant V change p.pt s P near
  rw [hC.self_of_nhds, Matrix.mul_assoc, Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun k _ => (fits p k j).const_mul (C i k)).congr_of_eventuallyEq ?_
  filter_upwards [hC] with z hz
  rw [hz, Matrix.mul_apply]

end SectionConjecture.LogBound.PlaneAnchor
