import SectionConjecture.LogBound.CatalogueLevels.IssuedTicketTables
import SectionConjecture.LogBound.SeedEstimates.CompleteTicketRow

/-!
# The finite comparison on the selected grades suffices

Trcal 114–189, 207–312 and 349–366. Enlarge the input family of
the very same measured disk by all completions that agree on its
selected grades. After pricing, complete the rest of the row from
the actual nominations. One sample still has to give the finite
comparison on every selected grade that occurs.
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
/-- The chosen sample is common to the whole selected page. At every
other occupied grade the returned notes still use the measured ticket
and the original table, with no comparison required of the sample. -/
theorem selected_ticket_tables (limits : WireLimits)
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
        let sel := fun j => (⟨b.preimage w, pick j⟩ : Bin R j)
        ∀ ν : U,
        (∀ j (occ : Occupied q j (sel j)),
          (pt j (sel j) occ).ReadsTicket (ticket j (sel j) occ) (shift₀ j (sel j) occ)
            (diag j (sel j) occ) (fun θ =>
              g ν j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ))) →
        Ready k₀ v.m q →
        ∃ (d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
          (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j))
          (notes : ℂ → ℝ → HodgeState.Flags (cols I) R),
          let shift := v.binShift d
          let p := v.reframe shift
          p = issued ∧
          (∀ j (l : Bin R j) occ, reduceP l.r (d j l occ) = action j l occ) ∧
          (∀ j (occ : Occupied q j (sel j)) θ,
            dist (recenter (g ν j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ))
              W (b.preimage w)) (recenter (paid j (sel j) occ θ) W (b.preimage w)) ≤
              4 * Real.exp (-k₀/4)) ∧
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
  let Rows := ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j)
  let U₁ := {z : U × Rows // ∀ j,
    z.2 j (b.preimage w) (pick j) = g z.1 j (b.preimage w) (pick j)}
  let read : U₁ → Rows := fun z => z.val.2
  have agree (z : U₁) (l : Λ) : let s := seats l
      g z.val.1 s.block (b.preimage w) (s.grade i) =
        read z s.block (b.preimage w) (s.grade i) := by
    intro s
    rw [show s.grade i = pick s.block from chosen l]
    exact (z.property s.block).symm
  have extended := admits_of_occupied r b w i D seats W g ℓ C ε κ Pt
    (fun z : U₁ => z.val.1) read agree raw
  have regular (z : U₁) (j) (θ : Spin) :
      let x := read z j (b.preimage w) (pick j) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      x.Regular ∧ x.B.L < N := by
    dsimp only [read]
    rw [z.property j]
    exact fits z.val.1 j θ
  obtain ⟨φ, y, pin, use⟩ :=
    issued_ticket_tables r b w i D seats W read ℓ C ε κ Pt F limits charge size len small
      he pick chosen extended regular bound
  refine ⟨φ, y, pin, ?_⟩
  intro m q J budget probe t σ wire pt ticket dom bill η G err holes d price issue card jets
    travel action lift rows v issued
  obtain ⟨rim, diag, shift₀, source, pay⟩ :=
    use q budget probe t wire pt ticket price issue card jets travel
  refine ⟨rim, diag, shift₀, source, ?_⟩
  intro sel ν selected ready
  obtain ⟨f, fixed, all⟩ :=
    complete_ticket_row F q wire pt ticket diag shift₀ sel (g ν) selected
  let z : U₁ := ⟨⟨ν, f⟩, fixed⟩
  obtain ⟨d, paid, notes, same, red, close, rights⟩ := pay z all ready
  refine ⟨d, paid, notes, same, red, ?_, rights⟩
  intro j occ θ
  have h := close j (sel j) occ θ
  change dist (recenter (f j (sel j).r (sel j).g _ _) W _) _ ≤ _ at h
  rw [fixed j] at h
  exact h

end SectionConjecture.LogBound.SeedEstimates.M5
