import SectionConjecture.LogBound.SeedEstimates.CentralAdmission
import SectionConjecture.LogBound.SeedEstimates.PreparedTicket

/-!
# Pay the page that was prepared at issue time

Basischange 70–105, trmark 189–220 and trwindow 92–116. The one pattern
admitted on the central seats is carried through the two changes of frame.
On a measured chart the conclusion applies to the observed table. Its
prepared page is the literal original program read at the new depths by
`TicketTable.prepared_at`.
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

variable [Tangent.Current]

set_option maxHeartbeats 400000 in
/-- The same paid flags give both tours and the disk on the prepared
page. Only the program uses the representative of the finite ticket. -/
theorem paid_prepared {H : ℝ} {L : ℕ}
    (he : 0 < ε)
    (raw : AdmitsUsing r (pages₀) b w D W gC ℓ C ε κ Pt φ y)
    (pick : ∀ j, R j (b.preimage w).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    (fits : ∀ ν j θ, let x := g ν j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      x.Regular ∧ x.B.L < N) :
    let page := r.page (b.preimage w) (pages₀)
    dist (y 0) Pt ≤ κ * √(Real.log k₀) ∧
    ∀ (ν : U) {m : ℕ} (q : Plan R m) {J : ℝ}
      (budget : Budget (cols I) m GridInputs.cap.width J
        (wireAmplitude (cols I) m J GridInputs.cap) ε)
      (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ) {σ : qbar →+* ℂ}
      (s : TicketTable F q ℓ σ),
    let v := Moving.ofPage budget b w D page q φ probe t s.rows
    let diag := homeFlags b w g pick ν q
    Ready k₀ v.m q →
    √(Nat.card v.m.src.J : ℝ) * (4 * Real.exp (-k₀/4)) ≤ ε/32 * √(Real.log k₀) →
    ∀ (d₀ d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
      (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j)),
    (∀ j l h, RegisteredRow q F s.wire s.point s.ticket W H L
      (v.marks diag (rootAngle ℓ)) j l h (d₀ j l h) (d j l h) (paid j l h)) →
    (∀ z : ℂ, ‖z‖ = Real.exp (-ℓ.S true) → ∀ α ∈ Set.range (rootAngle ℓ),
      ∀ l, let j := (seats l).block
        ∀ h : Occupied q j ⟨b.preimage w, pick j⟩,
          recenter (gC ν j (b.preimage w) (pick j) z α) W (b.preimage w) =
            recenter (placed (d₀ j ⟨b.preimage w, pick j⟩ h)
              (g ν j (b.preimage w) (pick j) z α)) W (b.preimage w)) →
    let p := v.reframe (v.binShift d)
    p = s.prepared budget b w D page φ probe t ∧
    ∃ notes : ℂ → ℝ → HodgeState.Flags (cols I) R,
      Ready k₀ p.m p.p ∧
      v.UsesBins (rootAngle ℓ) d (fun j l h => placed (d₀ j l h) ∘ paid j l h)
        (v.binShift d) notes ∧
      (∀ θ j K l, let x := p.marks notes (rootAngle ℓ) θ j K l
        x.Regular ∧ x.B.L < N) ∧
      SlotTours (ι := cols I) (Tag := fun j => (F j).Tag) (T := fun j => (F j.1).T)
        (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
        q s.written s.letters (fun j => (F j.1).G.chart) (fun j => (F j.1).V j.2)
        k₀ p.temp.width H L det N (p.marks notes (rootAngle ℓ)) ∧
      SpecAt p.temp.width k₀ (ℓ.S true) C (ε/16)
        (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y
        (Set.range (rootAngle ℓ)) := by
  intro page
  refine ⟨raw.2, ?_⟩
  intro ν m q J budget probe t σ s v diag ready bound d₀ d paid rows same
  have disk := central_spec r b w i D seats W g ℓ C ε κ Pt F gC raw pick chosen
    ν q budget probe t s d₀ ready same
  exact v.disk_at_ticket W diag (rootAngle ℓ) d₀ d paid s he ready
    (fun _ => rfl) _ y disk (fun _ _ _ _ => rfl) bound (by
      intro θ j K u vacant
      change ¬ Occupied q j ⟨K,u⟩ at vacant
      simp only [Moving.marks, diag, homeFlags, ite_eq_right vacant]
      exact fits ν j θ) rows

end SectionConjecture.LogBound.SeedEstimates.M5
