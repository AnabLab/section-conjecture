import SectionConjecture.LogBound.SeedEstimates.ObservedPayment
import SectionConjecture.LogBound.SeedEstimates.PageProgram

/-!
# Re-read the actual moving page

Trmark 189–220, 298–318 and trwindow 92–116. Fix the page, the pattern
and the entire ticket table before observing the branch. The page written
at the observed depths with the measured frame changes agrees with the
re-reading of this particular program, including its preparation.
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
    (s : TicketTable F p ℓ σ) {J ε : ℝ}
    (budget : Budget I m GridInputs.cap.width J
      (wireAmplitude I m J GridInputs.cap) ε)
    (b : CentralBand) (w : ℕ) (D : FI)
    {sh : BlockShape} {A : PairedData} (page : BlockPage I R sh A)
    (φ : Pattern A.X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)

local notation "v₀" => Moving.ofPage budget b w D page p φ probe t s.rows

/-- At issue time the original finite frame fixes each feed of the page. -/
def prepared : Moving I (w ^ 2 : ℕ) J ε :=
  (v₀).reframe ((v₀).binShift s.representative)

local notation "vᵢ" => prepared s budget b w D page φ probe t

variable {Y : Type} {q : (prepared s budget b w D page φ probe t).Chart Y}
    (a : s.OnChart (v := prepared s budget b w D page φ probe t) rfl q)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (S : Y → ℝ) (ψ : Y → Circle)
    (W : ∀ z, (s.rows z).A → ℝ) (hW : ∀ z u, W z ((s.rows z).axis u) = ℓ'.S u)
    (phase : ∀ z, (s.rows z).A → Circle)
    (hS : ∀ z, S ∘ q.wire z = W z) (hψ : ∀ z x, phase z x = ψ (q.wire z x))

local notation "s₁" => a.observed ℓ' σ' hd S ψ W hW hS
local notation "u₁" => Moving.ofPage budget b w D page p φ probe t (TicketTable.rows (s₁))
local notation "r₁" => HRead.moving (Moving.reread (vᵢ) ℓ' σ' hd W hW phase)

include hψ in
theorem prepared_at :
    (u₁).reframe ((u₁).binShift (s₁).representative) = (r₁) :=
  a.observed_eq (v₀).m ℓ' σ' hd S ψ W hW phase hS hψ rfl

variable [Tangent.Current] {fuel : ThermalData (w ^ 2 : ℕ)} (grid : GridW fuel GridInputs.cap)
    (diag : ℂ → ℝ → HodgeState.Flags I R) (arg : Spin → ℝ)
    {d₀ d : ∀ j (l : Bin R j), Occupied p j l → GL (I j) ℤ_[2]}
    {paid : ∀ j (l : Bin R j), Occupied p j l → Spin → Smooth (I j)}
    {L : ℕ} {H : ℝ}

include hψ in
/-- Program equality uses the fixed ticket. The visits and the actual
flags still use the measured changes, even at repeated slots. -/
theorem prepared_measured
    (rows : ∀ j l h, RegisteredRow p F (s₁).wire (s₁).point (s₁).ticket grid H L
      ((u₁).marks diag arg) j l h (d₀ j l h) (d j l h) (paid j l h)) :
    (u₁).reframe ((u₁).binShift d) = (r₁) :=
  a.registered_eq (v₀).m ℓ' σ' hd S ψ W hW phase hS hψ grid diag arg rfl rows

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable
