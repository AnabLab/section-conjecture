import SectionConjecture.LogBound.SeedEstimates.TicketTours
import SectionConjecture.LogBound.SeedEstimates.IssuedCentralBins

/-!
# Simultaneous payment of the named tables in the issued program

Trcal 114–189, 207–312 and 349–366. First choose the common pattern
and centre, then fix a ticket at each occupied bin. The roster price
pays for all crossings. Keep their nominations before comparing a
single candidate from the original family with every bin at once.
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

open RootedSweep Construction Schanuel.ThermalPrice

variable [Tangent.Current] [OriginalSpaceLaws] {N L det : ℕ} {H : ℝ}
  (F : ∀ j, FrameCover (cols I j) N det)

local notation "tags₀" => Σ j, FrameCover.Tag (F j)
local notation "chart₀" => fun j : tags₀ => NamedFrame.chart (FrameCover.G (F (Sigma.fst j)))
local notation "open₀" => fun j : tags₀ => FrameCover.V (F (Sigma.fst j)) (Sigma.snd j)

set_option maxHeartbeats 400000 in
/-- Read a whole measured page with the preassigned central actions.
The only comparison with the sample uses the actual nominations,
and all the slot tours refer to that same sample. -/
theorem issued_ticket_tables (limits : WireLimits)
    (charge : limits.C ≤ H) (size : (limits.C₀ : ℝ) ≤ H) (len : 2 * limits.n₀ + 1 ≤ L)
    (small : Real.exp (-k₀ / 4) ≤ 1/8)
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
      ∀ {m : ℕ} (q : Plan R m) {J : ℝ}
        (budget : Budget (cols I) m GridInputs.cap.width J
          (wireAmplitude (cols I) m J GridInputs.cap) ε)
        (probe : Probe Y.X) (t : ℝ) {σ : qbar →+* ℂ}
        (wire : ∀ j (l : Bin R j), Occupied q j l → Wire ⟨FI.of (cols I j), l.r⟩ ℓ σ)
        (pt : ∀ j l occ, TablePoint (F j).G (wire j l occ))
        (ticket : ∀ j l occ, Wire.Ticket (LetterTable.write (wire j l occ) (pt j l occ).rows))
        [∀ j l occ, IsDomain (wire j l occ).S.A]
        {bill : WireCost} {η G err : ℝ} {holes d : ℕ},
      Paired.PricedEntry (cols I) bill η G (wireAmplitude (cols I) m J GridInputs.cap)
        (J + GridInputs.cap.width) err limits.D limits.H limits.u limits.t limits.C
        limits.m limits.n₀ limits.C₀ holes d a.c.fuel →
      (∀ j l occ, (wire j l occ).Issued k₀ limits.D limits.H limits.u limits.t limits.C
        limits.m limits.n₀ limits.C₀) →
      (∀ j l occ, (wire j l occ).S.C.holes.card ≤ holes) →
      (∀ j l occ, 1 ≤ (wire j l occ).C) →
      (∀ j l occ, (wire j l occ).Room → ∀ wet : (wire j l occ).Wet,
        ∃ (diag : Spin → Smooth (cols I j)) (x : FrameCover.Crossing (pt j l occ) wet W H diag),
          Real.exp (-(k₀ ^ limits.t)) ≤ x.atEnd.δ ∧
          4 * Real.exp (-(limits.u * k₀)) ≤ x.r₀) →
      let action := fun j l occ =>
        (ticket j l occ).matrix (LetterTable.program (wire j l occ) (pt j l occ).rows)
      let lift := fun j (l : Bin R j) (occ : Occupied q j l) =>
        (Wire.Letters.lift_level l.r (action j l occ)).choose
      let rows := rowFamily (ι := cols I) q
        (fun j l occ => LetterTable.write (wire j l occ) (pt j l occ).rows)
        (fun j l occ => LetterTable.letters (wire j l occ) (pt j l occ).rows)
      let v := Moving.ofPage budget b w D page q φ probe t rows
      let issued := v.reframe (v.binShift lift)
      PricedRim rows bill k₀ η G (wireAmplitude (cols I) m J GridInputs.cap)
        (J + GridInputs.cap.width) limits.C d ∧
      ∃ (diag : ∀ j l, Occupied q j l → Spin → Smooth (cols I j))
        (shift₀ : ∀ j l occ, (wire j l occ).M.G),
        (∀ j l occ, ∃ (wet : (wire j l occ).Wet)
            (x : FrameCover.Crossing (pt j l occ) wet W H (diag j l occ)),
          Real.exp (-(k₀ ^ limits.t)) ≤ x.atEnd.δ ∧
          4 * Real.exp (-(limits.u * k₀)) ≤ x.r₀ ∧ x.Nominated (shift₀ j l occ)) ∧
        ∀ ν : U,
        let direct := fun θ j (l : Bin R j) =>
          g ν j l.r l.g (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
        (∀ j l occ, (pt j l occ).ReadsTicket (ticket j l occ) (shift₀ j l occ)
          (diag j l occ) (fun θ => direct θ j l)) →
        Ready k₀ v.m q →
        ∃ (d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
          (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j))
          (notes : ℂ → ℝ → HodgeState.Flags (cols I) R),
          let shift := v.binShift d
          let p := v.reframe shift
          p = issued ∧
          (∀ j (l : Bin R j) occ, reduceP l.r (d j l occ) = action j l occ) ∧
          (∀ j (l : Bin R j) occ θ, dist (recenter (direct θ j l) W l.r)
            (recenter (paid j l occ θ) W l.r) ≤ 4 * Real.exp (-k₀/4)) ∧
          Ready k₀ p.m p.p ∧
          v.UsesBins (rootAngle ℓ) d paid shift notes ∧
          (∀ θ j K l, let x := p.marks notes (rootAngle ℓ) θ j K l
            x.Regular ∧ x.B.L < N) ∧
          SlotTours (ι := cols I) (Tag := fun j => (F j).Tag) (T := fun j => (F j.1).T)
            (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block) q
            (fun j l occ => LetterTable.write (wire j l occ) (pt j l occ).rows)
            (fun j l occ => LetterTable.letters (wire j l occ) (pt j l occ).rows)
            (chart₀) (open₀) k₀ p.temp.width H L det N
            (p.marks notes (rootAngle ℓ)) ∧
          SpecAt p.temp.width k₀ (ℓ.S true) C (ε/16)
            (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y
            (Set.range (rootAngle ℓ)) := by
  intro page Y
  obtain ⟨φ, y, pin, use⟩ :=
    issued_central_bins (N := N) (H := H) (L := L) (det := det)
      (Tag := fun j => (F j).Tag) (T := fun j => (F j.1).T)
      (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
      r b w i D seats W g ℓ C ε κ Pt (chart₀) (open₀) he pick chosen raw fits bound
  refine ⟨φ, y, pin, ?_⟩
  intro m q J budget probe t σ wire pt ticket dom bill η G err holes d price issue card jets
    travel action lift rows v issued
  obtain ⟨rim, diag, shift₀, source, pay⟩ :=
    priced_ticket_tours (ι := cols I) q F wire pt W limits price issue card jets
      charge size len small ticket travel
  refine ⟨rim, diag, shift₀, source, ?_⟩
  intro ν direct agree ready
  exact use q action budget probe t
    (fun j l occ => LetterTable.write (wire j l occ) (pt j l occ).rows)
    (fun j l occ => LetterTable.letters (wire j l occ) (pt j l occ).rows) ready ν
    (pay (fun θ j K l => g ν j K l (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) agree)

end SectionConjecture.LogBound.SeedEstimates.M5
