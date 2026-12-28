import SectionConjecture.LogBound.SeedEstimates.OccupiedNotes
import SectionConjecture.LogBound.SeedEstimates.FixedVisits
import SectionConjecture.LogBound.SeedEstimates.PageProgram

/-!
# A single admitted disk before the issued wires of each marking

Trcal 114–189 and 349–366. Keep the chosen pattern and centre of
the original landing. Complete the table at unused grades only.
For any marked plan and its given family, the sourced shift is the
prescribed one at every occupied bin of that plan.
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
open scoped Grid Alphabet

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

/-- Use the given plan with its original family at all its slots.
All comparisons are on the same grid and use the same disk exponent. -/
theorem paid_at_lift {N : ℕ} (he : 0 < ε)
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
        (probe : Probe Y.X) (t : ℝ) {σ : qbar →+* ℂ} (wires : Family (cols I) q ℓ σ),
        let v := Moving.ofPage budget b w D page q φ probe t wires
        Ready k₀ v.m q →
        ∀ (d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
          (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j)),
        (∀ j (l : Bin R j) h θ, dist (recenter
          (g ν j l.r l.g (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) W l.r)
          (recenter (paid j l h θ) W l.r) ≤ 4 * Real.exp (-k₀/4)) →
        (∀ j l h θ, let x := paid j l h θ
          x.Regular ∧ x.B.L < N) →
        ∃ notes : ℂ → ℝ → HodgeState.Flags (cols I) R,
          let shift := v.binShift d
          let p := v.reframe shift
          Ready k₀ p.m p.p ∧
          v.UsesBins (rootAngle ℓ) d paid shift notes ∧
          (∀ θ j K l, let x := p.marks notes (rootAngle ℓ) θ j K l
            x.Regular ∧ x.B.L < N) ∧
          SpecAt p.temp.width k₀ (ℓ.S true) C (ε/16)
            (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y
            (Set.range (rootAngle ℓ)) := by
  classical
  intro page Y
  let F : U × (∀ j, Bin R j → Prop) → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j) :=
    fun u j K t => if u.2 j ⟨K, t⟩ then g u.1 j K t
      else g u.1 j (b.preimage w) (pick j)
  have same (u : U × (∀ j, Bin R j → Prop)) (l : Λ) :
      let s := seats l
      g u.1 s.block (b.preimage w) (s.grade i) = F u s.block (b.preimage w) (s.grade i) := by
    simp only [F, show (seats l).grade i = pick (seats l).block from chosen l, ite_self]
  obtain ⟨φ, y, spec, pin⟩ :=
    admits_of_occupied r b w i D seats W g ℓ C ε κ Pt Prod.fst F same raw
  refine ⟨φ, y, pin, ?_⟩
  intro ν m q J budget probe t σ wires v ready d paid close regular
  let u : U × (∀ j, Bin R j → Prop) := (ν, Occupied q)
  refine v.paid_at_bins W (fun z α j K l => F u j K l z α) (rootAngle ℓ) d paid he
    ready (fun _ => rfl) y (spec u) bound ?_ ?_ regular
  · intro θ j K t vacant
    change ¬ u.2 j ⟨K, t⟩ at vacant
    simp only [Moving.marks, F, ite_eq_right vacant]
    exact fits ν j θ
  · intro j l h θ
    change u.2 j ⟨l.r, l.g⟩ at h
    simp only [Moving.marks, F, ite_eq_left h]
    exact close j l h θ

end SectionConjecture.LogBound.SeedEstimates.M5
