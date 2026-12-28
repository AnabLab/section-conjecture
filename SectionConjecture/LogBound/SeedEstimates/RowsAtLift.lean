import SectionConjecture.LogBound.SeedEstimates.PaymentAtLift
import SectionConjecture.LogBound.SeedEstimates.IssuedRows

/-!
# The issued wires on the admitted page

Trmark 155–220 and trcal 114–189, 207–312. Apply the change of
grid and payment to the very same letters, with one representative
across all the occurrences of a bin in this plan.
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

set_option maxHeartbeats 400000 in
/-- Use the given plan with its original family at all its slots.
All comparisons are on the same grid and use the same disk exponent. -/
theorem paid_rows_at_lift {N : ℕ} {H : ℝ} {L det : ℕ}
    {Tag : B → Type} {T : (Σ j, Tag j) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (cols I j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))
    (he : 0 < ε)
    (pick : ∀ j, R j (b.preimage w).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    (raw : AdmitsAt r (pages₀) b w D W g ℓ C ε κ Pt)
    (fits : ∀ ν j θ, let x := g ν j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      x.Regular ∧ x.B.L < N)
    (bound : √(Nat.card (r.shape (fun l => LeafSeat.shape (n l))).J : ℝ) *
      (4 * Real.exp (-k₀/4)) ≤ ε/32 * √(Real.log k₀)) :
    let page := r.page (b.preimage w) (pages₀)
    let Y := Band.regionWire (b.band w) D
    ∃ (φ : Pattern (r.stdWire (b.preimage w) (fun l => pageWire (n l) (b.preimage w))).X
        (Band.regionWire (b.preimage w) D).X) (y : ℂ → a.c.fuel.A Y.X),
      dist (y 0) Pt ≤ κ * √(Real.log k₀) ∧
      ∀ (ν : U) {m : ℕ} (q : Plan R m) {J : ℝ}
        (budget : Budget (cols I) m GridInputs.cap.width J
          (wireAmplitude (cols I) m J GridInputs.cap) ε)
        (probe : Probe Y.X) (t : ℝ) {σ : qbar →+* ℂ}
        (wire : ∀ j (l : Bin R j), Occupied q j l → Wire ⟨FI.of (cols I j), l.r⟩ ℓ σ)
        (letters : ∀ j (l : Bin R j) (h : Occupied q j l), (wire j l h).Letters),
      let v := Moving.ofPage budget b w D page q φ probe t
        (rowFamily (ι := cols I) q wire letters)
      Ready k₀ v.m q →
      BinTours (ι := cols I) q wire letters W E V H L det N
        (fun θ j K l => g ν j K l (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) →
        ∃ (d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
          (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j))
          (notes : ℂ → ℝ → HodgeState.Flags (cols I) R),
          let shift := v.binShift d
          let p := v.reframe shift
          Ready k₀ p.m p.p ∧
          v.UsesBins (rootAngle ℓ) d paid shift notes ∧
          (∀ θ j K l, let x := p.marks notes (rootAngle ℓ) θ j K l
            x.Regular ∧ x.B.L < N) ∧
          SlotTours (ι := cols I) q wire letters E V k₀ p.temp.width H L det N
            (p.marks notes (rootAngle ℓ)) ∧
          SpecAt p.temp.width k₀ (ℓ.S true) C (ε/16)
            (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y
            (Set.range (rootAngle ℓ)) := by
  intro page Y
  obtain ⟨φ, y, pin, all⟩ :=
    paid_at_lift r b w i D seats W g ℓ C ε κ Pt he pick chosen raw fits bound
  refine ⟨φ, y, pin, ?_⟩
  intro ν m q J budget probe t σ wire letters v ready use
  obtain ⟨d, paid, good, close, walk⟩ := rowFamily.tours (ι := cols I) q wire letters W E V
    (fun θ j K l => g ν j K l (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) use
  obtain ⟨notes, start, matched, regular, spec⟩ :=
    all ν q budget probe t (rowFamily (ι := cols I) q wire letters) ready d paid close good
  exact ⟨d, paid, notes, start, matched, regular,
    matched.tours E V (rowLetters (ι := cols I) q wire letters) walk, spec⟩

end SectionConjecture.LogBound.SeedEstimates.M5
