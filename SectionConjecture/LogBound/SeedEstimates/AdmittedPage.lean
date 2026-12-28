import SectionConjecture.LogBound.SeedEstimates.NominatedPage

/-!
# Install the measured page on the selected layer

Trcal 349–366. Keep the pattern, disk and centre returned on the
antidiagonal of the grid. For each marking the comparison may then
use its own wires. Only the occupied errors enter the transfer.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open HodgeState ArchSlice Transport.PeriodCalibration
open scoped Grid Alphabet

attribute [local instance] Arena.Facts.holds

universe u

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
    {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr)
    {B : Type} [Fintype B] {ι : B → Type} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage ι R (sh l) (data i l))
    (b : CentralBand) (D : FI)
    {A : ℕ → Type} (g : ∀ i, A i → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (ι j))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, (Q.engine i).arena (Band.regionWire (b.band (sch.scale i)) D).X)

local notation "W₀" => fun i j => G.sheet i (j, -j)

set_option maxHeartbeats 400000 in
/-- One pattern and disk at this index work for all markings with
their original grades. The plan, budget and probe can be supplied
separately at each marking. -/
theorem nominated_on_layer {i : ℕ}
    (h : i ∈ admits r pages b sch.scale D (W₀) g ℓ C' ε κ Pt) :
  letI := Fintype.ofFinite (r.shape sh).J
  let w := sch.scale i
  let S := (ℓ i).S true
  let sector := Set.range (rootAngle (ℓ i))
  let page := r.page (b.preimage w) (pages i)
  ∃ (φ : Pattern (r.stdWire (b.preimage w) (data i)).X (Band.regionWire (b.preimage w) D).X)
    (y : ℂ → (Q.engine i).arena (Band.regionWire (b.band w) D).X),
    dist (y 0) (Pt i) ≤ κ * √(Real.log (w ^ 2 : ℕ)) ∧
    ∀ (ν : A i) {m : ℕ} (q : Plan R m) {J η : ℝ}
      (budget : Budget ι m GridInputs.cap.width J (wireAmplitude ι m J GridInputs.cap) η)
      (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)
      {σ : qbar →+* ℂ} (wires : Family ι q (ℓ i) σ)
      (f : ℂ → ℝ → BlockStates ι R (Q.engine i).arena) {ε₁ : ℝ},
      ε / 32 ≤ ε₁ →
      (∀ z, ‖z‖ = Real.exp (-S) → ∀ u ∈ sector,
        ∑ j, (page.blocks j).error (directNotes (R := fun _ => R) (W₀) g i ν z u)
          (f z u) ^ 2 ≤ ((ε₁ - ε / 32) * √(Real.log (w ^ 2 : ℕ))) ^ 2) →
      let v := Moving.ofPage budget b w D page q φ probe t wires
      SpecAt v.temp.width (w ^ 2 : ℕ) S (C' i) ε₁
        (fun z u => v.m.sample v.temp.width (f z u)) y sector := by
  let := Fintype.ofFinite (r.shape sh).J
  intro w S sector page
  obtain ⟨φ, y, spec₀, pin⟩ := h
  refine ⟨φ, y, pin, ?_⟩
  intro ν m q J η budget probe t σ wires f ε₁ hε cost
  have spec₁ := spec₀ ν
  rw [direct_installed (R := fun _ => R) r pages b sch.scale D (W₀) g i φ ν] at spec₁
  exact (nominated_page r (pages i) b w D q budget φ probe t wires (C' i)
    (fun _ : Unit => directNotes (R := fun _ => R) (W₀) g i ν) (fun _ => f) y
    (Pt i) κ sector hε (fun _ => spec₁) pin (fun _ => cost)).1 ()

end SectionConjecture.LogBound.SeedEstimates.M5
end
