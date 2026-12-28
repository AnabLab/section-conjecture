import SectionConjecture.LogBound.SeedEstimates.OccupiedError
import SectionConjecture.LogBound.SeedEstimates.IssuedAdmission

/-!
# The direct song on the occupied landing

Trcal 114–189. The image of the measured page is unchanged under
extension to a full table agreeing on each selected grade.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Active Active.Stage
open scoped Grid Alphabet

universe u

attribute [local instance] Arena.Facts.holds

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {Λ : Type u}
    {n : Λ → FI} (r : SourceRecipe Λ)
    (b : CentralBand) (w i : ℕ) (D : FI)
    (seats : ∀ l, LeafSeat I R (fun _ : ℕ => b.preimage w) (n l))
    {A : Arena} (W : ℤ → ComplexState A GridInputs.cap Unit)
    {U : Type} (g : U → ∀ a (K : Region), R a K.len → ℂ → ℝ → Smooth (cols I a))
    (ℓ : PrescribedBranch ℂ) (C ε κ : ℝ) (Pt : A (Band.regionWire (b.band w) D).X)

local notation "pages₀" => fun a => LeafSeat.page (seats a) i

/-- Completing the unused grades leaves both the issued charts and the disk intact. -/
theorem admits_of_occupied_using
    {φ : DigitWindows.Pattern (r.stdWire (b.preimage w) (fun l => pageWire (n l) (b.preimage w))).X
      (Band.regionWire (b.preimage w) D).X}
    {y : ℂ → A (Band.regionWire (b.band w) D).X}
    {U' : Type} (π : U' → U)
    (f : U' → ∀ a (K : Region), R a K.len → ℂ → ℝ → Smooth (cols I a))
    (same : ∀ ν l, let s := seats l
      g (π ν) s.block (b.preimage w) (s.grade i) = f ν s.block (b.preimage w) (s.grade i))
    (raw : AdmitsUsing r (pages₀) b w D W g ℓ C ε κ Pt φ y) :
    AdmitsUsing r (pages₀) b w D W f ℓ C ε κ Pt φ y := by
  let := Fintype.ofFinite (r.shape (fun l => LeafSeat.shape (n l))).J
  let page := r.page (b.preimage w) (pages₀)
  obtain ⟨hy, pin⟩ := raw
  refine ⟨fun ν => ?_, pin⟩
  refine SamplePages.transfer page.blocks _ ((φ.pre page.order).post
    (SamplePages.restore b w D)) (hy (π ν)) le_rfl ?_
  intro z hz α hα
  exact (occupied_error r seats W i (fun a K j => g (π ν) a K j z α)
    (fun a K j => f ν a K j z α) fun l =>
      congrFun (congrFun (same ν l) z) α).trans (sq_nonneg _)

/-- The same pattern and disk work with any completion away from
the selected grades. Agreement is required for every occurrence. -/
theorem admits_of_occupied
    {U' : Type} (π : U' → U)
    (f : U' → ∀ a (K : Region), R a K.len → ℂ → ℝ → Smooth (cols I a))
    (same : ∀ ν l, let s := seats l
      g (π ν) s.block (b.preimage w) (s.grade i) = f ν s.block (b.preimage w) (s.grade i))
    (raw : AdmitsAt r (pages₀) b w D W g ℓ C ε κ Pt) :
    AdmitsAt r (pages₀) b w D W f ℓ C ε κ Pt := by
  obtain ⟨φ, y, h⟩ := raw
  exact ⟨φ, y, admits_of_occupied_using r b w i D seats W g ℓ C ε κ Pt π f same h⟩

end SectionConjecture.LogBound.SeedEstimates.M5
