import SectionConjecture.LogBound.SeedEstimates.PageFilter

/-!
# One local disk in the measured arena

At a given lift the admission test reads only that lift's data.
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

/-- The measured disk and the prescribed target at one lift. The
pattern and the disk precede all markings of this lift. -/
def AdmitsAt {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : Λ → PairedData}
    (page : ∀ l, BlockPage n R (sh l) (data l))
    (b : CentralBand) (w : ℕ) (D : FI)
    {A : Arena} (W : ℤ → ComplexState A GridInputs.cap Unit)
    {N : Type} (g : N → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : PrescribedBranch ℂ) (C' ε κ : ℝ)
    (Pt : A (Band.regionWire (b.band w) D).X) : Prop :=
  let root := r.page (b.preimage w) page
  ∃ (φ : DigitWindows.Pattern (r.stdWire (b.preimage w) data).X
      (Band.regionWire (b.preimage w) D).X)
    (y : ℂ → A (Band.regionWire (b.band w) D).X),
    (∀ ν, SpecAt GridInputs.cap.width (w ^ 2 : ℕ) (ℓ.S true) C' (ε / 32)
      (fun z α => (SamplePages.moving b w D root.blocks (φ.pre root.order)).sample
        GridInputs.cap.width (fun a K j => recenter (g ν a K j z α) W K))
      y (Set.range (rootAngle ℓ))) ∧
      dist (y 0) Pt ≤ κ * √(Real.log (w ^ 2 : ℕ))

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage n R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) D).X)


theorem mem_admits_iff (i : ℕ) :
    i ∈ admits r pages b w D W g ℓ C' ε κ Pt ↔
      AdmitsAt r (pages i) b (w i) D (W i) (g i) (ℓ i) (C' i) ε κ (Pt i) := Iff.rfl

end SectionConjecture.LogBound.SeedEstimates.M5
