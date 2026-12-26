import SectionConjecture.LogBound.SeedEstimates.Calibrate
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.GridTest

/-!
# Gates on a common two-variable chart

Proof-SeedSquare §§1 and 4, trmark lines 269–305. Descend a
mesh of gates to the same arithmetic field on every wire. The
phase and the gate come from the same mesh, including before
specializing the phases to constants in the cloud.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Transport Adapter Jet Puiseux
open scoped Grid Alphabet

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : qbar →+* ℂ}
    {φ : K →+* qbar} {k η : ℝ} {P : Pool} {o : Extras} {d M : ℕ}

variable (ι p P o d) in
/-- One pool of allowed steps and one depth, with the actual
band, label set, and region of each wire. -/
abbrev MarkedMesh :=
  ∀ z, MeshData P o d (band ι p z)

namespace MarkedMesh

variable (v : MarkedMesh ι p P o d)

variable (φ k η) in
/-- Use the descended Puiseux matrices at the very frequencies
of the price sample. -/
abbrev gates :
    ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool K) :=
  fun n z => (v z).fleet φ k η n

/-- Converting to the units of the moving seed costs a factor
of the square root of two, independently of the replica. -/
def charge (M : ℕ) (η : ℝ) := Pool.fee M * η * √2

theorem charge_eq (M n : ℕ) (k η : ℝ) :
    charge M η * uMac k n = Pool.fee M * η * signal k n := by
  rw [charge, uMac, mul_assoc, mul_div_cancel₀ _ (by positivity : √(2:ℝ) ≠ 0)]

variable [OriginalSpaceLaws] [NumberField K]
    (a : ThermalData k) (h : P.TestedData o d k η σ φ ℓ M)

include h

/-- The modulus is uniform over the issued gates at every depth. -/
theorem modulus : GateModulus a.c ℓ (σ.comp φ) (v.gates φ k η) :=
  ⟨P.Strike o d φ k η, fun n z => (v z).strike φ h.cover k η n,
    fun D _ he => Pool.chime o d φ h.degree h.air h.fit a.c.tick a.c.free D he⟩

omit [OriginalSpaceLaws] in
/-- Use the exact signal on both sides of the comparison.
The cost bound holds eventually, whereas the matrix equality
holds even for individual indices outside that set. -/
theorem signalAt (z : B × Fin N) :
    SignalAt a ℓ (σ.comp φ) (v.gates φ k η) z ((v z).signalAt σ ℓ.S) (charge M η) := by
  constructor
  · intro n
    filter_upwards [a.c.free (Pool.sturdy o h.rate φ h.degree h.air h.fit n)] with i hi
    rw [charge_eq, a.c.tick]
    exact hi ((v z).strike φ h.cover k η n i)
  · intro n θ i
    have wire := (v z).strike φ h.cover k η n i
    have f := (Pool.MeshSubfield.read wire.splice.1 (h.air.lake θ) le_rfl).1
    have b := (Pool.MeshSubfield.read wire.splice.2 (h.air.lake θ) le_rfl).1
    rw [← map_inv] at b
    rw [Pool.tint, ← h.degree, ← ℓ.e_eq_mesh, upU_val, absoluteM_up] at f b
    exact ⟨⟨f, .top⟩, ⟨b, .top⟩⟩
  · intro n θ i
    rw [MeshData.signalAt, ← Pool.rise ((v z).chord ..) h.cover,
      Pool.tint, ← h.degree, ← ℓ.e_eq_mesh, upU_val, evalM_up]
    rfl

end MarkedMesh
end
end SectionConjecture.LogBound.SeedEstimates
