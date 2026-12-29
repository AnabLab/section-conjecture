import SectionConjecture.LogBound.SeedEstimates.RowOrigin
import SectionConjecture.LogBound.TorusSamples.SampledRowColumns
import SectionConjecture.LogBound.JointPlan.Centres.ClockedPaidLocations

/-!
# Reading the two paid locations of an installed row

Use the retained generator identification before reading the ordinary
certificate. This keeps the coefficient bound on the original Hodge
datum and both location bounds on the installed datum.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres Scales
open JointPlan.Centres.FactorialColumns
attribute [local instance] Place.field

set_option maxHeartbeats 400000 in
/-- Read the hypotheses of the sampled comparison from the same witness
as the installed point. The two clock roots may be different. -/
theorem RowOrigin.paid_locations {sh S : MarkedWires.Shape} {h d R : ℕ} {v : Place}
    {row : Row sh h R v} {T W : FI} (gen : row.chart.equationGenerators = T)
    {J : Ranks.Hodge h d R} {A : HodgeData S J} {ι : A.jets.equationGenerators.α ↪ T.α}
    (kept : RowOrigin row (Equiv.cast (congrArg FI.α gen)).toEmbedding d A ι)
    (b : Sample row.chart.torusAndLie) (main : Location (onColumns T W A ι) false)
    (arc : Location (onColumns T W A ι) true)
    {B : Band} {k e s T₀ Q : ℝ} {θ : ℂ} {a N : ℕ} {u tb ta : ℂˣ}
    (hk : 1 ≤ k) (adm : B.admits e s) (ordinary : row.chart.ReadOrdinary B k)
    (size : row.chart.EquationSize Q) (unit : ∀ j, main.point j ≠ 0)
    (scales : main.inputScale = arc.inputScale)
    (scale : main.inputScale = (onColumns T W A ι).scales a)
    (left : main.theta = θ) (right : arc.theta = (ta ^ N).val) (point : HEq arc.point b.point)
    (root : (tb ^ N).val = θ) (clocked : b.Clocked k s (u ^ N) (ta ^ N).val)
    (small : ‖b.time‖ < T₀)
    (sharp : ∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)) ∧
      ‖(b.point j)⁻¹‖ ≤ Real.exp k) :
    A.jets.EquationSize Q ∧ arc.theta = b.time ∧
      PaidLocationBounds main B k s T₀ θ a N u tb ∧
      PaidLocationBounds arc B k s T₀ θ a N u ta := by
  subst T
  cases kept with
  | @sampled _ _ source path marking ranks omitted hR =>
    have cols := row.sampled_columns path marking source d W ranks omitted hR
    unfold LiftChart.ReadOrdinary at ordinary
    rw [← cols.1] at ordinary
    exact ⟨source.equationSize_data (row.sampled path marking) d 0 0 0 0 0
      ranks omitted hR size, clocked_paid_locations b main arc hk adm ordinary
        unit scales scale left right rfl point root clocked small sharp⟩

end SectionConjecture.LogBound.TorusSamples.Reserved
