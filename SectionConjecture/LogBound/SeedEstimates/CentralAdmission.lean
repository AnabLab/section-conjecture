import SectionConjecture.LogBound.SeedEstimates.FixedTicket
import SectionConjecture.LogBound.SeedEstimates.OccupiedSample

/-!
# Apply the admission on the central grades to the original ticket

Trmark 189–220, basischange 70–105 and trwindow 92–116. The sample
is the one prepared from the issued charts. Its central grades read
the home flags after a single placement per bin, at each selected seat.
The direct crossing and all approximation estimates keep the unplaced
home, including when the same bin occurs repeatedly.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters
open scoped Grid Alphabet UpperHalfPlane

attribute [local instance] Arena.Facts.holds

universe u

variable {B : Type} [Fintype B] {I : B → FI} {R : B → ℕ → Type} {Λ : Type u}
    {n : Λ → FI} (r : SourceRecipe Λ)
    (b : CentralBand) (w i : ℕ) (D : FI)
    (seats : ∀ l, LeafSeat I R (fun _ : ℕ => b.preimage w) (n l))
    {a : ThermalData (w ^ 2 : ℕ)} (W : GridW a GridInputs.cap)
    {U : Type} (g : U → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))
    (ℓ : PrescribedBranch ℂ) (C ε κ : ℝ)
    (Pt : a.c.fuel.A (Band.regionWire (b.band w) D).X)

local notation "pages₀" => fun l => LeafSeat.page (seats l) i
local notation "k₀" => ((w ^ 2 : ℕ) : ℝ)

open RootedSweep
variable {N det : ℕ} (F : ∀ j, FrameCover (cols I j) N det)

variable {φ : Pattern (r.stdWire (b.preimage w) (fun l => pageWire (n l) (b.preimage w))).X
    (Band.regionWire (b.preimage w) D).X}
  {y : ℂ → a.c.fuel.A (Band.regionWire (b.band w) D).X}

variable (gC : U → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))

/-- The actual ticket in central coordinates. Only the tested angles
on the selected grades of the prescribed page enter this comparison. -/
theorem central_spec
    (raw : AdmitsUsing r (pages₀) b w D W gC ℓ C ε κ Pt φ y)
    (pick : ∀ j, R j (b.preimage w).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    (ν : U) {m : ℕ} (q : Plan R m) {J : ℝ}
    (budget : Budget (cols I) m GridInputs.cap.width J
      (wireAmplitude (cols I) m J GridInputs.cap) ε)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)
    {σ : qbar →+* ℂ} (s : TicketTable F q ℓ σ)
    (d₀ : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2]) :
    let page := r.page (b.preimage w) (pages₀)
    let v := Moving.ofPage budget b w D page q φ probe t s.rows
    let diag := homeFlags b w g pick ν q
    Ready k₀ v.m v.p →
    (∀ z : ℂ, ‖z‖ = Real.exp (-ℓ.S true) → ∀ α ∈ Set.range (rootAngle ℓ),
      ∀ l, let j := (seats l).block
        ∀ h : Occupied q j ⟨b.preimage w, pick j⟩,
          recenter (gC ν j (b.preimage w) (pick j) z α) W (b.preimage w) =
            recenter (placed (d₀ j ⟨b.preimage w, pick j⟩ h)
              (g ν j (b.preimage w) (pick j) z α)) W (b.preimage w)) →
    SpecAt GridInputs.cap.width k₀ (ℓ.S true) C (ε/32)
      (fun z α => v.m.sample GridInputs.cap.width (v.reads W (v.central diag d₀) z α))
      y (Set.range (rootAngle ℓ)) := by
  let := Fintype.ofFinite (r.shape (fun l => LeafSeat.shape (n l))).J
  classical
  intro page v diag ready same
  let mix (z : ℂ) (α : ℝ) : HodgeState.Flags (cols I) R := fun j K u =>
    if (⟨K,u⟩ : Bin R j) = ⟨b.preimage w, pick j⟩ ∧ j ∈ Set.range (fun l => (seats l).block)
    then gC ν j K u z α
    else v.central diag d₀ z α j K u
  have test : SpecAt GridInputs.cap.width k₀ (ℓ.S true) C (ε/32)
      (fun z α => v.m.sample GridInputs.cap.width (v.reads W mix z α))
      y (Set.range (rootAngle ℓ)) := by
    refine SamplePages.transfer page.blocks _ ((φ.pre page.order).post
      (SamplePages.restore b w D)) (raw.1 ν) le_rfl ?_
    intro z hz α hα
    refine (occupied_error r seats W i (fun j K t => gC ν j K t z α)
      (mix z α) ?_).trans (sq_nonneg _)
    intro l
    have used : (seats l).block ∈ Set.range (fun t => (seats t).block) := ⟨l, rfl⟩
    simp only [mix, show (seats l).grade i = pick (seats l).block from chosen l, used,
      and_self, ite_true]
  refine ⟨test.holo, test.caps, ?_, test.center⟩
  intro z hz α hα
  have coincidence : v.m.sample GridInputs.cap.width (v.reads W mix z α) =
      v.m.sample GridInputs.cap.width (v.reads W (v.central diag d₀) z α) := by
    refine sample_occupied ready _ _ _ ?_
    intro j a ha
    by_cases h : a = ⟨b.preimage w, pick j⟩ ∧ j ∈ Set.range (fun l => (seats l).block)
    · obtain ⟨rfl, l, rfl⟩ := h
      have used : (seats l).block ∈ Set.range (fun t => (seats t).block) := ⟨l,rfl⟩
      simp only [Moving.reads, mix, used, and_self, ite_true, Moving.central, Moving.binShift, dite_eq_left ha,
        diag, homeFlags, ite_self]
      exact same z hz α hα l ha
    · dsimp only [Moving.reads, mix]
      split
      · rename_i hp
        exact (h hp).elim
      · rfl
  rw [← coincidence]
  exact test.circle z hz α hα

end SectionConjecture.LogBound.SeedEstimates.M5
