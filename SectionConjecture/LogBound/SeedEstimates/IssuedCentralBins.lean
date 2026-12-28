import SectionConjecture.LogBound.SeedEstimates.PaymentAtLift
import SectionConjecture.LogBound.SeedEstimates.IssuedRows
import SectionConjecture.LogBound.SeedEstimates.BinReduction

/-!
# The issued moving program at the central reductions

Trmark 187–220 and 306–318, trcal 114–189 and 207–312. Lift each
specified finite action before the reading. The measured lifts need
only agree after reduction. Use them unchanged for the angular marks
and tours, and identify the full preparation with the issued one.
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
/-- Prescribe the finite action once per occupied bin. The same measured
correction gives the price and every repeated visit. The preparation,
including the original order of the source feeds, is the issued one. -/
theorem issued_central_bins {N : ℕ} {H : ℝ} {L det : ℕ}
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
      ∀ {m : ℕ} (q : Plan R m)
        (action : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) (Word l.r)),
      let lift := fun j (l : Bin R j) (occ : Occupied q j l) =>
        (Wire.Letters.lift_level l.r (action j l occ)).choose
      ∀ {J : ℝ}
        (budget : Budget (cols I) m GridInputs.cap.width J
          (wireAmplitude (cols I) m J GridInputs.cap) ε)
        (probe : Probe Y.X) (t : ℝ) {σ : qbar →+* ℂ}
        (wire : ∀ j (l : Bin R j), Occupied q j l → Wire ⟨FI.of (cols I j), l.r⟩ ℓ σ)
        (letters : ∀ j (l : Bin R j) (h : Occupied q j l), (wire j l h).Letters),
      let v := Moving.ofPage budget b w D page q φ probe t
        (rowFamily (ι := cols I) q wire letters)
      let issued := v.reframe (v.binShift lift)
      Ready k₀ v.m q →
      ∀ ν : U,
      let direct := fun θ j (l : Bin R j) => g ν j l.r l.g (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      (∀ j (l : Bin R j) (occ : Occupied q j l),
        ∃ (d : GL (cols I j) ℤ_[2]) (paid : Spin → Smooth (cols I j)),
          reduceP l.r d = action j l occ ∧
          (∀ θ, (paid θ).Regular ∧ (paid θ).B.L < N) ∧
          (∀ θ, dist (recenter (direct θ j l) W l.r) (recenter (paid θ) W l.r) ≤
            4 * Real.exp (-k₀/4)) ∧
          ∀ wet, let x := placed d ∘ paid
            (letters j l occ).TourAt wet k₀ GridInputs.cap.width H L det N x
              (fun θ => (HodgeState.labels (x θ) l.r).toEquiv)
              (fun θ => ChartStart E V j (x θ))) →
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
          SlotTours (ι := cols I) q wire letters E V k₀ p.temp.width H L det N
            (p.marks notes (rootAngle ℓ)) ∧
          SpecAt p.temp.width k₀ (ℓ.S true) C (ε/16)
            (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y
            (Set.range (rootAngle ℓ)) := by
  intro page Y
  obtain ⟨φ, y, pin, all⟩ :=
    paid_at_lift r b w i D seats W g ℓ C ε κ Pt he pick chosen raw fits bound
  refine ⟨φ, y, pin, ?_⟩
  intro m q action lift J budget probe t σ wire letters v issued ready ν direct use
  choose d paid reduced good close walk using use
  have same : v.reframe (v.binShift d) = issued := by
    apply v.reframe_binShift_eq d lift
    intro j l occ
    exact (reduced j l occ).trans (Wire.Letters.lift_level l.r (action j l occ)).choose_spec.symm
  obtain ⟨notes, start, matched, regular, spec⟩ :=
    all ν q budget probe t (rowFamily (ι := cols I) q wire letters) ready d paid close good
  refine ⟨d, paid, notes, same, reduced, close, start, matched, regular, ?_, spec⟩
  refine matched.tours (D := H) (L := L) (det := det) (N := N)
    E V (rowLetters (ι := cols I) q wire letters) ?_
  intro z
  let l := q.bin z
  have occ : Occupied q z.1 l := ⟨z.2, rfl⟩
  exact wireOnBand.tours (band (cols I) q z) (e := (I z.1).dec) (f := (I z.1).fin)
    (temp := GridInputs.cap)
    (wire z.1 l occ) (letters z.1 l occ) (ChartStart E V z.1)
    (d z.1 l occ) (paid z.1 l occ) (walk z.1 l occ)

end SectionConjecture.LogBound.SeedEstimates.M5
