import SectionConjecture.LogBound.TateSeeds.CuspPath

/-!
# Sampling the same scalar paths at the arithmetic and complex phases

Addendum Proposition 15 and Proof-SeedSquare §4. The scalar wire
uses the cusp coordinate only. Identify the entire one-variable
signal before choosing a sampling page or passing to a limit.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Transport Adapter Puiseux MovingGates MarkedCharts
open FullRows BoundaryCosts.Physical
open scoped Grid Alphabet

namespace CuspPath

variable {P : Pool} {o : Extras} {d : ℕ} {L : TensorBand}

variable (P o d L) in
/-- Scalar paths on one wire. -/
abbrev Family :=
  ∀ (l : ℕ → ℕ) (i : ℕ), CuspPath P o d (L.area l i)

variable (r : Family P o d L)

/-- Use the same routes in the arithmetic mesh. -/
abbrev paths : MarkedPath.Family P o d L := fun l i => (r l i).path

variable (σ : qbar →+* ℂ) (S : Bool → ℝ)

/-- The one-variable analytic signal, directly on the seed gates. -/
def signal : L.Signal := fun θ l i D =>
  evalM σ (P.tint S θ ∘ cuspSlot) ((r l i).seed D).val

/-- Insertion into the two-variable pool leaves the signal unchanged. -/
theorem signal_eq : (MarkedPath.mesh (paths r)).signalAt σ S = signal r σ S := by
  funext θ l i D
  let v := r l i
  change evalM σ (P.tint S θ)
    (gate HahnSeries.C v.ρ D (v.C * D) v.r.shear v.point).val = _
  rw [v.inserted, renameGate_val, evalM_rename]
  rfl

/-- Independence holds already at every intermediate truncation. -/
theorem private_signal {θ θ' : Spin} (e : θ false = θ' false) :
    signal r σ S θ = signal r σ S θ' := by
  have h : P.tint S θ ∘ cuspSlot = P.tint S θ' ∘ cuspSlot := by
    funext x
    change _ * ((θ false : Circle) : ℂ) = _ * ((θ' false : Circle) : ℂ)
    rw [e]
  unfold signal
  rw [h]

/-- When the restricted vertex markings converge, the signal is
the actual transport on the evaluated one-variable chart. -/
theorem signal_gate (θ : Spin) (l : ℕ → ℕ) (i D : ℕ)
    (h : ∀ j f, Absolute σ (P.tint S θ ∘ cuspSlot) ((r l i).fibre j f)) :
    signal r σ S θ l i D =
      (gate σ (r l i).ρ D ((r l i).C * D) (r l i).r.shear
        (evalMarkings σ (P.tint S θ ∘ cuspSlot) h)).val :=
  evalM_gate σ _ _ D _ _ h

end CuspPath

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] [NumberField K] {ℓ : PrescribedBranch K}
    {σ : qbar →+* ℂ} {φ : K →+* qbar} {k η : ℝ} {P : Pool} {o : Extras} {d M : ℕ}
    (r : ∀ z, CuspPath.Family P o d (band ι p z))

/-- The mesh of all scalar wires. -/
abbrev tateMesh : MarkedMesh ι p P o d := pathMesh (fun z => CuspPath.paths (r z))

/-- The input to `Physical.realize_tate` for every board and page.
The witness is the original Tate gate descended at the sampled mode. -/
theorem tate_slot (cover : ↑o.2.1 ⊆ Set.range φ) (k η : ℝ) (n : ℕ) (z : B × Fin N) (i : ℕ) :
    (tateMesh r).gates φ k η n z i ∈ Set.range (renameGate cuspSlot) := by
  let v := r z (TensorBand.span n) i
  let D := TensorBand.tone k η n i
  exact ⟨downU φ (v.seed D), (v.descend φ cover D).symm⟩

/-- Use the original one-variable signal in the scalar test. -/
theorem tate_signal (a : ThermalData k) (h : P.TestedData o d k η σ φ ℓ M) (z : B × Fin N) :
    SignalAt a ℓ (σ.comp φ) ((tateMesh r).gates φ k η) z
      (CuspPath.signal (r z) σ ℓ.S) (MarkedMesh.charge M η) := by
  rw [← CuspPath.signal_eq]
  exact (tateMesh r).signalAt a h z

end
end SectionConjecture.LogBound.SeedEstimates
