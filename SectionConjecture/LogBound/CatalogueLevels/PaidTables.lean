import SectionConjecture.LogBound.CatalogueLevels.PaidLandings
import SectionConjecture.LogBound.SeedEstimates.TableTours

/-!
# The marked table at a measured lift

Trcal 114–189, 207–312 and 349–366. The measured page fixes the
pattern and the disk first. The price of the resulting table gives
room for each crossing. The shifted notes and the accuracy estimate
apply to the original roster with these very letters.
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
/-- Use the roster price itself to pay the measured lift. No tour
or convergence premise is needed for a grade outside the plan. -/
theorem PaysRows.tables (limits : WireLimits)
    (paid : PaysRows (N := N) (H := H) (L := L) (det := det)
      (Tag := fun j => (F j).Tag) (T := fun j => (F j.1).T)
      (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
      r b w i D seats W g ℓ C ε κ Pt (chart₀) (open₀))
    (charge : limits.C ≤ H) (size : (limits.C₀ : ℝ) ≤ H) (len : 2 * limits.n₀ + 1 ≤ L)
    (small : Real.exp (-k₀ / 4) ≤ 1/8) :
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
        (pt : ∀ j l occ, TablePoint (F j).G (wire j l occ))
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
        ∃ x : FrameCover.Crossing (pt j l occ) wet W H
          (fun θ => g ν j l.r l.g (swirl (ℓ.S true) θ) (rootAngle ℓ θ)),
          Real.exp (-(k₀ ^ limits.t)) ≤ x.atEnd.δ ∧
          4 * Real.exp (-(limits.u * k₀)) ≤ x.r₀) →
      let rows := rowFamily (ι := cols I) q
        (fun j l occ => LetterTable.write (wire j l occ) (pt j l occ).rows)
        (fun j l occ => LetterTable.letters (wire j l occ) (pt j l occ).rows)
      let v := Moving.ofPage budget b w D page q φ probe t rows
      PricedRim rows bill k₀ η G (wireAmplitude (cols I) m J GridInputs.cap)
        (J + GridInputs.cap.width) limits.C d ∧
      (Ready k₀ v.m q →
        ∃ (d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
          (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j))
          (notes : ℂ → ℝ → HodgeState.Flags (cols I) R),
          let shift := v.binShift d
          let p := v.reframe shift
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
            (Set.range (rootAngle ℓ))) := by
  obtain ⟨φ, y, pin, use⟩ := paid
  intro page Y
  refine ⟨φ, y, pin, ?_⟩
  intro ν m q J budget probe t σ wire pt dom bill η G err holes d price issue card jets travel
  have both := priced_table_tours (ι := cols I) q F wire pt W limits price issue card jets
    charge size len small (fun θ j K l => g ν j K l (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) travel
  exact ⟨both.1, fun ready => use ν q budget probe t _ _ ready both.2⟩

end SectionConjecture.LogBound.SeedEstimates.M5
