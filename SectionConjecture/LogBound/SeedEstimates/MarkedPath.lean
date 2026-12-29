import SectionConjecture.LogBound.MovingGates.RouteSplice
import SectionConjecture.LogBound.MovingGates.Eval
import SectionConjecture.LogBound.SeedEstimates.Mesh

/-!
# From paths of marked vertices to a common signal

The two projections from the marked path give the arithmetic
gate and the doubled complex transport. The absolute convergence
hypothesis is on the markings themselves at the two-variable
restriction. No equality of the two doubled matrices is assumed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Transport Adapter Puiseux MovingGates MarkedCharts
open scoped Grid Alphabet

/-- A marked path on one label set. The markings are pulled back
to the two-variable disk. Store the step bounds for both directions
and all mode counts, with the same shears and vertices throughout. -/
structure MarkedPath (P : Pool) (o : Extras) (d : ℕ)
    (X : Type) [Fintype X] [DecidableEq X] where
  S : Bottom
  M : MarkedChart S
  ρ : M.G → Equiv.Perm X
  n : ℕ
  depth : 1 + n + 1 + 8 ≤ d
  shear : Fin (n+1) → Equiv.Perm X
  γ : Fin (n+1) → (M.F.A →+* Puiseux Bool qbar)
  C : ℕ
  forth (D : ℕ) (i : Fin n) : P.bits o D
    (step HahnSeries.C ρ D (C*D) (γ i.castSucc) (γ i.succ))
  back (D : ℕ) (i : Fin n) : P.bits o D
    (step HahnSeries.C ρ D (C*D) (γ i.succ) (γ i.castSucc))

namespace MarkedPath

variable {P : Pool} {o : Extras} {d : ℕ} {L : TensorBand}

variable (P o d L) in
/-- Select the path at each page and cloud index before the
phase or the vertical continuation is chosen. -/
abbrev Family :=
  ∀ (l : ℕ → ℕ) (i : ℕ), MarkedPath P o d (L.area l i)

variable (r : Family P o d L)

/-- The doubled transport has determinant one even if either
of the two truncated individual transports is singular. -/
def mesh : MeshData P o d L where
  g l i D :=
    let y := r l i
    gate HahnSeries.C y.ρ D (y.C * D) y.shear y.γ
  chord l i D := shear_routes (r l i).depth ((r l i).forth D) ((r l i).back D)

variable {σ : qbar →+* ℂ} {S : Bool → ℝ}

variable (σ S) in
/-- Absolute convergence of the markings at the evaluation points. -/
def Converges : Prop :=
  ∀ θ l i j f, Absolute σ (P.tint S θ) ((r l i).γ j f)

variable (hr : Converges r σ S)

/-- The signal used for complex continuation, in both sectors. -/
def reading : L.Signal := fun θ l i D =>
  let y := r l i
  (gate σ y.ρ D (y.C * D) y.shear
    (evalMarkings σ (P.tint S θ) (hr θ l i))).val

/-- Pointwise equality before taking any cloud limit. -/
theorem signal_eq : (mesh r).signalAt σ S = reading r hr := by
  funext θ l i D
  exact evalM_gate σ (P.tint S θ) (r l i).ρ D ((r l i).C * D) (r l i).shear (hr θ l i)

end MarkedPath

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] [NumberField K] {ℓ : PrescribedBranch K}
    {σ : qbar →+* ℂ} {φ : K →+* qbar} {k η : ℝ} {P : Pool} {o : Extras} {d M : ℕ}
    (r : ∀ z, MarkedPath.Family P o d (band ι p z))

/-- All wires on this plan, over a single coefficient field. -/
abbrev pathMesh : MarkedMesh ι p P o d := fun z => MarkedPath.mesh (r z)

/-- Specialize the gate comparison to the actual evaluated paths. -/
theorem path_signal (a : ThermalData k) (h : P.TestedData o d k η σ φ ℓ M)
    (z : B × Fin N) (hr : MarkedPath.Converges (r z) σ ℓ.S) :
    SignalAt a ℓ (σ.comp φ) ((pathMesh r).gates φ k η) z
      (MarkedPath.reading (r z) hr) (MarkedMesh.charge M η) := by
  rw [← MarkedPath.signal_eq]
  exact (pathMesh r).signalAt a h z

end
end SectionConjecture.LogBound.SeedEstimates
