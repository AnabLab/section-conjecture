import SectionConjecture.LogBound.SeedEstimates.PlaceChart

/-!
# One cusp argument for the common and arc calculations

Trmark 397–425. Both horizontal starts of the placed wires restrict
to the identical root argument, including when a wire has its own
indexing of the shared variables.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open PriceChange.RoleSlots Moving
open scoped Grid Alphabet Classical

variable {b b' : TensorBand} {ℓ ℓ' : PrescribedBranch ℂ} {σ σ' : qbar →+* ℂ}
    {p : Wire b ℓ σ} {p' : Wire b' ℓ' σ'} {R : Type} [Zero R]

theorem root_start {A : Type} {j : p.A ↪ A} {k : A} (h : j (p.axis false) = k)
    (z : A → R) :
    keepCusp k z ∘ j = Pi.single (p.s.ι none) (z k) := by
  rw [← h, p.cusp]
  funext a
  by_cases ha : a = p.s.ι none
  · subst a; simp [keepCusp]
  · simp [keepCusp, ha, j.injective.ne ha]

theorem paired_start {Δ : Type} {j : p.A ↪ (Bool ⊕ Δ)}
    {j' : p'.A ↪ (Option Δ ⊕ Bool ⊕ Δ)}
    (hc : j (p.axis false) = wireAxes.cusp)
    (ha : j' (p'.axis false) = Sum.inr wireAxes.cusp) (z : Arc Δ → R) :
    let d := z (shared (moving false))
    keepCusp wireAxes.cusp (z ∘ shared ∘ wire) ∘ j = Pi.single (p.s.ι none) d ∧
    keepCusp (Sum.inr wireAxes.cusp) (z ∘ arcWire) ∘ j' = Pi.single (p'.s.ι none) d :=
  ⟨root_start hc _, root_start ha _⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
