import SectionConjecture.LogBound.JointPlan.Centres.MovingReset

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre

open OAI.AlgebraicGeometry.ZilberPink Grid Transport
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Groups
open Nonstandard ValuedLattice MarkedWires Active Realization MeasuredFlags
open ProbeProducts Matrix
open scoped Alphabet

attribute [local instance] group

variable {Z : Systems} {K : Region} {h d : ℕ}
  {R : Ingress Z K h d} {Ω : Type} (m : MarkedFibre R Ω) (ω : Ω)

/-- The relative change acts on the output of the old marking. -/
theorem reset_of_shift (x z : Smooth Z.moving.α) (g : GL Z.moving.α ℤ_[2])
    (hx : (primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark ω).moving =
      reduceP K x.moveZ)
    (hg : reduceP K g = reduceP K (z.moveZ⁻¹ * x.moveZ)) :
    m.reset ω z = renameP K g⁻¹ := by
  let ρ : GL Z.moving.α ℤ_[2] →* Equiv.Perm (CTag Z.moving.α K) :=
    (DigitWindows.ccontra _).comp (reduceP K)
  have same : ρ g = ρ (z.moveZ⁻¹ * x.moveZ) :=
    congrArg (DigitWindows.ccontra _) hg
  have action : ρ g⁻¹ = ρ x.moveZ⁻¹ * (ρ z.moveZ⁻¹)⁻¹ := by
    rw [map_inv ρ g, same, map_mul ρ, _root_.mul_inv_rev, map_inv ρ x.moveZ]
  rw [reset, m.moving_of_level ω x hx]
  apply AddEquiv.ext
  intro a
  exact congrArg (fun f : Equiv.Perm (CTag Z.moving.α K) => f a) action.symm

end SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre
