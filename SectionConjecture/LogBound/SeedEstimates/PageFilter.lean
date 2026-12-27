import SectionConjecture.LogBound.SeedEstimates.InstalledDisk

/-!
# One pattern and one disk before all markings

M5. A stage chooses the pattern of the displayed page and the field
together. Both witnesses descend through the same filter test, so the
order of choice is unchanged even when the pattern varies with the
stage.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Active Active.Stage
open scoped Grid Alphabet

universe u

variable [Tangent.Current] {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage (fun b => n b × n b) R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) D).X)


/-- The test on the ordered block product. -/
def admits : Set ℕ := {i | ∃ (φ : DigitWindows.Pattern
    (r.stdWire (b.preimage (w i)) (data i)).X (Band.regionWire (b.preimage (w i)) D).X)
    (y : ℂ → A i (Band.regionWire (b.band (w i)) D).X),
    (∀ ν : N i, SpecAt GridInputs.cap.width (w i ^ 2 : ℕ) ((ℓ i).S true) (C' i) (ε / 32)
      (direct (R := fun _ => R) r pages b w D W g i φ ν) y (Set.range (rootAngle (ℓ i)))) ∧
      dist (y 0) (Pt i) ≤ κ * √(Real.log (w i ^ 2 : ℕ))}

/-- The installed expression in the calibration, before the second
allowance for the comparison to the generating line. -/
theorem eventually_installed {u₀ v : ℕ → ℕ} {c : ℕ} {U : Filter (Stage u₀ v c)}
    (hU : Tendsto Stage.world U World.good)
    (h : ∀ᶠ q in U, test (M := q.world) (admits r pages b w D W g ℓ C' ε κ Pt) q.i) :
    ∀ᶠ i in indices hU, ∃ (φ : DigitWindows.Pattern
      (r.stdWire (b.preimage (w i)) (data i)).X (Band.regionWire (b.preimage (w i)) D).X)
      (y : ℂ → A i (Band.regionWire (b.band (w i)) D).X),
      (∀ ν : N i, SpecAt GridInputs.cap.width (w i ^ 2 : ℕ) ((ℓ i).S true) (C' i) (ε / 32)
        (fun z α => installed r (pages i) b D φ (directNotes (R := fun _ => R) W g i ν z α))
        y (Set.range (rootAngle (ℓ i)))) ∧
      dist (y 0) (Pt i) ≤ κ * √(Real.log (w i ^ 2 : ℕ)) := by
  filter_upwards [(Active.Stage.mem hU).mpr h] with i hi
  obtain ⟨φ, y, hy, hc⟩ := hi
  refine ⟨φ, y, fun ν => ?_, hc⟩
  rw [← direct_installed (R := fun _ => R) r pages b w D W g i φ ν]
  exact hy ν

end SectionConjecture.LogBound.SeedEstimates.M5
