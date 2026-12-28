import SectionConjecture.LogBound.SeedEstimates.OccupiedNotes
import SectionConjecture.LogBound.SeedEstimates.PageProgram
import SectionConjecture.LogBound.SeedEstimates.RegisteredDisk

/-!
# The admitted disk on the original central program

Trmark 189–220, trwindow 92–116 and trcal 349–363. On the common disk
the chosen central instruction only has to agree with the admission
on the tested circle. Its sample, hence the input of the invoice,
is the one specified before the observation.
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
variable [Tangent.Current] {N det : ℕ} (F : ∀ j, FrameCover (cols I j) N det)

/-- Complete the diagonal outside the plan on the known landing.
The completion is immaterial on slots with a paid return. -/
def homeFlags (pick : ∀ j, R j (b.preimage w).len)
    (ν : U) {m : ℕ} (q : Plan R m) (s : ℂ) (α : ℝ) : HodgeState.Flags (cols I) R := by
  classical
  exact fun j K t => (if Occupied q j ⟨K,t⟩ then g ν j K t
    else g ν j (b.preimage w) (pick j)) s α

set_option maxHeartbeats 400000 in
/-- Use the moving program of the preassigned central pattern.
Neither equality of patterns nor a change of the issued gate is
inferred from equality of their values. -/
theorem paid_fixed_ticket {H : ℝ} {L : ℕ}
    (he : 0 < ε)
    (pick : ∀ j, R j (b.preimage w).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    {φ : Pattern (r.stdWire (b.preimage w) (fun l => pageWire (n l) (b.preimage w))).X
      (Band.regionWire (b.preimage w) D).X}
    {y : ℂ → a.c.fuel.A (Band.regionWire (b.band w) D).X}
    (raw : AdmitsUsing r (pages₀) b w D W g ℓ C ε κ Pt φ y)
    (fits : ∀ ν j θ, let x := g ν j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      x.Regular ∧ x.B.L < N) :
    let page := r.page (b.preimage w) (pages₀)
    let Y := Band.regionWire (b.band w) D
    dist (y 0) Pt ≤ κ * √(Real.log k₀) ∧
    ∀ (ν : U) {m : ℕ} (q : Plan R m) {J : ℝ}
      (budget : Budget (cols I) m GridInputs.cap.width J
        (wireAmplitude (cols I) m J GridInputs.cap) ε)
      (probe : Probe Y.X) (t : ℝ) {σ : qbar →+* ℂ}
      (s : TicketTable F q ℓ σ) (mC : SampleProduct (cols I) R Y.X),
    let v : Moving (cols I) k₀ J ε :=
      { R := R, N := m, p := q, Y := Y.X, m := mC, q := probe, t := t
        temp := GridInputs.cap, A := wireAmplitude (cols I) m J GridInputs.cap
        budget := budget, amplitude := le_rfl, ℓ := ℓ, σ := σ, r := s.rows }
    let diag := homeFlags b w g pick ν q
    let observed := Moving.ofPage budget b w D page q φ probe t s.rows
    Ready k₀ mC q →
    √(Nat.card mC.src.J : ℝ) * (4 * Real.exp (-k₀/4)) ≤ ε/32 * √(Real.log k₀) →
    ∀ (d₀ d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
      (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j)),
    (∀ j l h, RegisteredRow q F s.wire s.point s.ticket W H L
      (v.marks diag (rootAngle ℓ)) j l h (d₀ j l h) (d j l h) (paid j l h)) →
    (∀ z : ℂ, ‖z‖ = Real.exp (-ℓ.S true) → ∀ α ∈ Set.range (rootAngle ℓ),
      mC.sample GridInputs.cap.width (v.reads W (v.central diag d₀) z α) =
        observed.m.sample GridInputs.cap.width (v.reads W diag z α)) →
    let p := v.reframe (v.binShift d)
    p = v.reframe (v.binShift s.representative) ∧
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
  classical
  intro page Y
  let f : U × (∀ j, Bin R j → Prop) → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j) :=
    fun u j K t => if u.2 j ⟨K,t⟩ then g u.1 j K t
      else g u.1 j (b.preimage w) (pick j)
  have same (u : U × (∀ j, Bin R j → Prop)) (l : Λ) :
      let s := seats l
      g u.1 s.block (b.preimage w) (s.grade i) = f u s.block (b.preimage w) (s.grade i) := by
    simp only [f, show (seats l).grade i = pick (seats l).block from chosen l, ite_self]
  obtain ⟨spec, pin⟩ :=
    admits_of_occupied_using r b w i D seats W g ℓ C ε κ Pt Prod.fst f same raw
  refine ⟨pin, ?_⟩
  intro ν m q J budget probe t σ s mC v diag observed ready bound d₀ d paid rows agree
  refine v.disk_at_ticket W diag (rootAngle ℓ) d₀ d paid s he ready (fun _ => rfl)
    _ y (spec (ν, Occupied q)) agree bound ?_ rows
  intro θ j K t vacant
  change ¬ Occupied q j ⟨K,t⟩ at vacant
  simp only [Moving.marks, diag, homeFlags, ite_eq_right vacant]
  exact fits ν j θ

end SectionConjecture.LogBound.SeedEstimates.M5
