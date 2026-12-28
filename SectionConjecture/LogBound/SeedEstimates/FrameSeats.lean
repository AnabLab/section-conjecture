import SectionConjecture.LogBound.SeedEstimates.NominatedPage
import SectionConjecture.LogBound.SeedEstimates.FrameFormats

/-!
# Seat the ordinary preimage page at the quoted size

Trcal 349–366. Each occupied grade and its hot reset anchor are on
the same translated band. The band width gives the seat bound with
no further dependence on the number or position of the labels.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.FramePages

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open HodgeState ArchSlice Transport.PeriodCalibration
open scoped Grid Alphabet
attribute [local instance] Arena.Facts.holds


open M5 CircleSeed.OrdinaryTree

variable (r : FramePages) {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc}
    (quote : r.formats.Reservation h d b hδ hB L) (z : r.Z)
    (band : CentralBand) {A : Type} (scale : A → ℕ)
    {R : r.B z → ℕ → Type}
    (s : ∀ l, LeafSeat (r.index z) R (fun i => band.preimage (scale i)) (r.n z l))

/-- Use all positions of the actual recipe, including repeated leaves.
No marking or target pattern is needed to fix this plan. -/
theorem assign (wide : band.width / Real.log 2 ≤ L) (i : A) (hi : 2 ≤ scale i ^ 2)
    (hR : ∀ b, Nonempty (R b 0)) :
    let v := ((r.recipe z).page (band.preimage (scale i)) (fun l => (s l).page i)).blocks
    let k := ((scale i ^ 2 : ℕ) : ℝ)
    ∃ (p : Plan R quote.count) (idx : ((r.recipe z).shape (r.formats.shape z)).J ↪ Fin quote.count),
      (SamplePages.sources v).Fits quote.count k ∧ p.Fits k ∧
      (∀ j, Copied p (idx j) (v j)) ∧
      ∃ e : (p.src (r.formats.ι z)).Z ≃+ (SamplePages.sources v).Z, AssignedReset v p idx e ∧
        ∀ {Y : Type} [AddCommGroup Y] (φ : Pattern (SamplePages.sources v).Z Y),
          Ready k (SamplePages.sample v φ) p := by
  refine nominated_seats (r.recipe z) (fun l => (s l).page i) band (scale i) L
    (quote.seats z) hi wide hR ?_
  refine SourceRecipe.used_lengths _ (fun l => (s l).page i) hi wide ?_
  induction r.recipe z with
  | leaf l =>
    rintro (j | j) <;> exact ⟨-band.move (scale i ^ 2), le_rfl⟩
  | plus _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | cold _ _ ih | hot _ _ ih => exact ih

end SectionConjecture.LogBound.SeedEstimates.FramePages
