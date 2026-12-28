import SectionConjecture.LogBound.SeedEstimates.FixedPattern
import SectionConjecture.LogBound.SeedEstimates.PreparedTicket
import SectionConjecture.LogBound.SeedEstimates.UnitFeed

/-!
# Preparation on the normalized H tickets

Trmark 298–332. All seats in the belt use the same source program on
the nominated page. The wire readings remain those of each raw seat.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups
open Nonstandard HodgeState Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters RootedSweep
open scoped Grid Alphabet UpperHalfPlane

variable {B : Type} [Fintype B] {I : B → Type} [∀ j, DecidableEq (I j)] [∀ j, Fintype (I j)]
    {R : B → ℕ → Type}
    {m N det : ℕ} {F : ∀ j, FrameCover (I j) N det}
    {p : Plan R m} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    [Tangent.Current] (s : TicketTable F p ℓ σ) {J ε : ℝ}
    (budget : Budget I m GridInputs.cap.width J
      (wireAmplitude I m J GridInputs.cap) ε)
    (b : CentralBand) (w : ℕ) (D : FI)
    {sh : BlockShape} {A : PairedData} (page : BlockPage I R sh A)
    (φ : Pattern A.X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)


/-- The source equality is on the original wire. Writing the columns does
not change that marking. Freeness then fixes the actual ticket change. -/
theorem fixed_of_central
    {d : ∀ j g h, Wire.ReservedPick (LetterTable.write (s.wire j g h) (s.point j g h).rows)}
    (start : ∀ j g h, ((s.wire j g h).γ 0).1 = (s.ticket j g h).central.1)
    (tips : ∀ j g h (x θ : Circle),
      (LetterTable.letters (s.wire j g h) (s.point j g h).rows).AtTips (d j g h).wet
        ((d j g h).s x θ) ((d j g h).m x θ) ((d j g h).τ x θ) ((d j g h).o x θ) x) :
    s.FixedPattern d := by
  refine ⟨?_, tips⟩
  intro j g h
  have step := (s.ticket j g h).factor (t := (s.ticket j g h).central) (shift := 1) (a := 1)
    (by rw [MarkedSystems.Torsor.push_one]; exact start j g h)
    (by rw [MarkedSystems.Torsor.push_one])
  exact (one_mul _).symm.trans step.symm

local notation "v₀" => Moving.ofPage budget b w D page p φ probe t s.rows

/-- The preparation on the issued ticket is literally the one on the fixed
page and pattern. Only the family of wire evaluations is indexed by the ticket. -/
theorem prepared_fixed
    {d : ∀ j g h, Wire.ReservedPick (LetterTable.write (s.wire j g h) (s.point j g h).rows)}
    (hp : s.FixedPattern d) :
    s.prepared budget b w D page φ probe t = (v₀) := by
  apply (v₀).reframe_trivial s.representative
  intro j g h
  exact (s.reduce_representative j g h).trans (hp.matrix_eq_one j g h)

variable {ℓ₀ : PrescribedBranch ℂ} {σ₀ : qbar →+* ℂ}

/-- Read this ticket in a belt whose other seats can use other wire families.
The page, chart pattern and instruction all come from the fixed program. -/
def atRows (r₀ : Family I p ℓ₀ σ₀) :
    HRead (Moving.ofPage budget b w D page p φ probe t r₀) :=
  ⟨ℓ, σ, s.rows⟩

theorem atRows_prepared (r₀ : Family I p ℓ₀ σ₀)
    {d : ∀ j g h, Wire.ReservedPick (LetterTable.write (s.wire j g h) (s.point j g h).rows)}
    (hp : s.FixedPattern d) :
    (s.atRows budget b w D page φ probe t r₀).moving = s.prepared budget b w D page φ probe t :=
  (s.prepared_fixed budget b w D page φ probe t hp).symm

variable {r : Family I p ℓ σ} {write : r = s.rows}
    {Y : Type} {q : (Moving.ofPage budget b w D page p φ probe t r).Chart Y}
    (a : s.OnChart (v := Moving.ofPage budget b w D page p φ probe t r) write q)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (S : Y → ℝ) (ψ : Y → Circle)
    (W : ∀ z, (r z).A → ℝ) (hW : ∀ z u, W z ((r z).axis u) = ℓ'.S u)
    (phase : ∀ z, (r z).A → Circle)
    (hS : ∀ z, S ∘ q.wire z = W z) (hψ : ∀ z x, phase z x = ψ (q.wire z x))

local notation "v₁" => Moving.ofPage budget b w D page p φ probe t r
local notation "s₁" => a.observed ℓ' σ' hd S ψ W hW hS
local notation "r₁" => HRead.moving (Moving.reread (v₁) ℓ' σ' hd W hW phase)

include hψ in
/-- On the measured chart the issued feed is still the one on the same
page. This compares whole moving programs before the output permutation. -/
theorem fixed_observed
    {d : ∀ j g h, Wire.ReservedPick (LetterTable.write (s.wire j g h) (s.point j g h).rows)}
    (hp : s.FixedPattern d) :
    (s₁).prepared budget b w D page φ probe t = (r₁) :=
  a.observed_eq (v₁).m ℓ' σ' hd S ψ W hW phase hS hψ
    ((v₁).source_trivial s.representative fun j g h =>
      (s.reduce_representative j g h).trans (hp.matrix_eq_one j g h)).symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable
