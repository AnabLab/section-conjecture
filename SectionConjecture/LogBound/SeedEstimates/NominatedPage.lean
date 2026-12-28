import SectionConjecture.LogBound.SeedEstimates.RecipeSeats
import SectionConjecture.LogBound.SeedEstimates.PageFilter
import SectionConjecture.LogBound.SeedEstimates.MeasuredPage

/-!
# Occupied bins before the marking reset

Trcal 349–366. Use the seats of the existing reservation.
At a lift, keep the pattern and the disk
on all markings of that lift. Transfer only the errors of occupied
blocks. The page, plan and the grade indices are unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open HodgeState ArchSlice Transport.PeriodCalibration
open scoped Grid Alphabet
attribute [local instance] Arena.Facts.holds

universe u

variable {B : Type} [Fintype B] {R : B → ℕ → Type} {N : ℕ} {ι : B → Type}

variable [∀ b, Finite (ι b)] {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : Λ → PairedData}
    (pages : ∀ l, BlockPage ι R (sh l) (data l))
    (b : CentralBand) (w : ℕ)

local notation "root₀" => r.page (b.preimage w) pages
local notation "height₀" => ((w ^ 2 : ℕ) : ℝ)

/-- Use the reserved size, without increasing it once the page is
known. In addition to Ready, keep the injection and the actual bins
for the assigned occurrences, including repeated occurrences. -/
theorem nominated_seats (L : ℝ) :
  SamplePages.Seats L (r.shape sh).W N →
  2 ≤ w ^ 2 → b.width / Real.log 2 ≤ L →
  (∀ x, Nonempty (R x 0)) →
  (r.All fun l => ∀ j, (((pages l).regions j).len : ℝ) ≤ L * Real.log height₀) →
  let v := (root₀).blocks
  ∃ (p : Plan R N) (idx : (r.shape sh).J ↪ Fin N),
    (SamplePages.sources v).Fits N height₀ ∧ p.Fits height₀ ∧
    (∀ j, Copied p (idx j) (v j)) ∧
    ∃ e : (p.src ι).Z ≃+ (SamplePages.sources v).Z, AssignedReset v p idx e ∧
      ∀ {Y : Type} [AddCommGroup Y] (φ : Pattern (SamplePages.sources v).Z Y),
        Ready height₀ (SamplePages.sample v φ) p := by
  intro seats hw hb hR hv v
  obtain ⟨q, hq⟩ := r.seat_page pages seats hw hb hR hv
  have hq₁ := hq (Pattern.iso (AddEquiv.refl _))
  obtain ⟨p, idx, hp, copied, reset⟩ :=
    seat_blocks v hR hq₁.one (N := N) hq₁.fits
  exact ⟨p, idx, hq₁.fits, hp, copied, reset⟩

variable {J ε : ℝ} (D : FI) (q : Plan R N)
    (budget : Budget ι N GridInputs.cap.width J (wireAmplitude ι N J GridInputs.cap) ε)
    (φ : Pattern (r.stdWire (b.preimage w) data).X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (wires : Family ι q ℓ σ)

local notation "mv₀" => Moving.ofPage budget b w D (root₀) q φ probe t wires

/-- At this lift, x is the measured song and f the song to be paid,
specialized in the application to Moving.reads W (mv.pairedNotes g).
The posted permutation is applied only after this comparison. -/
theorem nominated_page {A : Arena} {Ω : Type} (C : ℝ)
    (x f : Ω → ℂ → ℝ → BlockStates ι R A)
    (y : ℂ → A (Band.regionWire (b.band w) D).X)
    (target : A (Band.regionWire (b.band w) D).X) (κ : ℝ) (sector : Set ℝ) {δ ε₁ : ℝ} :
  letI := Fintype.ofFinite (r.shape sh).J
  let S := ℓ.S true
  δ ≤ ε₁ →
  (∀ ω, SpecAt GridInputs.cap.width height₀ S C δ
    (fun z u => installed r pages b D φ (x ω z u)) y sector) →
  dist (y 0) target ≤ κ * √(Real.log height₀) →
  (∀ ω z, ‖z‖ = Real.exp (-S) → ∀ u ∈ sector,
    ∑ j, ((root₀).blocks j).error (x ω z u) (f ω z u) ^ 2 ≤
      ((ε₁ - δ) * √(Real.log height₀)) ^ 2) →
  (∀ ω, SpecAt (mv₀).temp.width height₀ S C ε₁
    (fun z u => (mv₀).m.sample (mv₀).temp.width (f ω z u)) y sector) ∧
  dist (y 0) target ≤ κ * √(Real.log height₀) := by
  let := Fintype.ofFinite (r.shape sh).J
  intro S hle spec₀ pin small
  refine ⟨fun ω => ?_, pin⟩
  exact SamplePages.transfer (root₀).blocks GridInputs.cap.width (mv₀).m.pat
    (spec r pages b D q budget φ probe t wires (x ω) y (spec₀ ω)) hle (small ω)

end SectionConjecture.LogBound.SeedEstimates.M5

end
