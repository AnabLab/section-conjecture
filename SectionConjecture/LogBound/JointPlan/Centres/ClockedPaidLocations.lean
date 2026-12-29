import SectionConjecture.LogBound.JointPlan.Centres.SampledLocations
import SectionConjecture.LogBound.JointPlan.Centres.SampledSlotBounds
import SectionConjecture.LogBound.TorusExpansion.ClockedSamples

/-!
# The two clock readings at the nominated locations

The ordinary minor test controls the common point. The issued sample
supplies the sharper forward estimate on the arc, while the clock
estimate supplies its reciprocal bound at the chosen depth.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open Scales TorusSamples

variable {S : MarkedWires.Shape} {h d R : ℕ} {J : Ranks.Hodge h d R} {A : HodgeData S J}

/-- The location hypotheses for one application of the sampled paid comparison. -/
structure PaidLocationBounds {side : Bool} (p : Location A side) (B : Band)
    (k s T₀ : ℝ) (θ : ℂ) (a N : ℕ) (u t : ℂˣ) : Prop where
  units : ∀ j, p.point j ≠ 0
  time : (t ^ N).val = p.theta
  ramp : ‖(u ^ N).val‖ = Real.exp (-(k ^ s))
  clock : p.theta = θ ∨ (‖p.theta‖ ≤ max 1 T₀ ∧ ‖p.theta⁻¹‖ ≤ Real.exp (k ^ s))
  points : ∀ j, ‖p.point j‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)) ∧
    ‖(p.point j)⁻¹‖ ≤ Real.exp (k ^ s)
  scale : p.inputScale = A.scales a

/-- Keep the clock identities of the installed test. Only the equality of
the point types is needed to read its heterogeneous arc-point identity. -/
theorem clocked_paid_locations {U : Type} {slots : (Fin h ⊕ Fin h) ↪ U}
    (b : Reserved.Sample slots) (main : Location A false) (arc : Location A true)
    {B : Band} {k e s T₀ : ℝ} {θ : ℂ} {a N : ℕ} {u tb ta : ℂˣ}
    (hk : 1 ≤ k) (adm : B.admits e s)
    (ordinary : OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (unit : ∀ j, main.point j ≠ 0) (scales : main.inputScale = arc.inputScale)
    (scale : main.inputScale = A.scales a)
    (left : main.theta = θ) (right : arc.theta = (ta ^ N).val)
    (fixed : A.jets.pointVariables.α = U) (point : HEq arc.point b.point)
    (root : (tb ^ N).val = θ) (clocked : b.Clocked k s (u ^ N) (ta ^ N).val)
    (small : ‖b.time‖ < T₀)
    (sharp : ∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (B.α + 10 * B.upper)) ∧
      ‖(b.point j)⁻¹‖ ≤ Real.exp k) :
    arc.theta = b.time ∧
      PaidLocationBounds main B k s T₀ θ a N u tb ∧
      PaidLocationBounds arc B k s T₀ θ a N u ta := by
  subst U
  have eq : arc.point = b.point := eq_of_heq point
  obtain ⟨read, ramp, clock, bounds⟩ := clocked
  have time := right.trans read.symm
  refine ⟨time, ⟨unit, root.trans left.symm, ramp, Or.inl left,
    ordinary_slot_bounds main unit hk adm ordinary, scale⟩,
    ⟨?_, right.symm, ramp, Or.inr ?_, ?_, scales.symm.trans scale⟩⟩
  · rw [eq]
    exact fun j => (bounds j).1
  · rw [time]
    exact ⟨small.le.trans (le_max_right _ _), clock.2⟩
  · rw [eq]
    exact fun j => ⟨(sharp j).1, (bounds j).2.2⟩

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
