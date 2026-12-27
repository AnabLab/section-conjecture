import SectionConjecture.LogBound.BoundaryCosts.PostMoving

/-!
# Arithmetic preparation after a change of marking

Trwindow 92–116. The new order belongs to the prepared sample
itself, before the cast or the private rotations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

open JointPlan.Centres

namespace Paired

variable {a} {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
  (v : Paired a ι I w η J ε e G M) (r : AddAut v.moving.Y)

/-- The invoice of the reset sample uses its posted pattern. All
priced gates and the scalar preparation are retained verbatim. -/
theorem post_order :
    (v.post r).moving.prep = v.moving.budget.invoice.order k
      ⟨v.moving.m.src, v.moving.m.pat.post r⟩ v.moving.p ∧
    (v.post r).scalar.prep = v.scalar.prep ∧
    (v.post r).move.gates = v.move.gates :=
  ⟨rfl, rfl, v.post_gates r⟩

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
