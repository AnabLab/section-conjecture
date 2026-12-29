import SectionConjecture.LogBound.SeedEstimates.GradeBins
import SectionConjecture.LogBound.SeedEstimates.PaidNotes

/-!
# Pay the original wire at every occupied bin

Trcal 114–189. Keep the moving sample, hence also its ordered wires,
before paying the change of frame. At each bin used in the plan the
shift and the two angular readings are prescribed. To extend to the
full table use the direct flags and identity shift off these bins.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open Presentation CAT Seating Arena SeedCompilation Wire.Letters
open scoped Grid Alphabet Real

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {a : ThermalData k} (W : GridW a v.temp)
    (direct : ℂ → ℝ → HodgeState.Flags ι v.R) (arg : Spin → ℝ)
    (d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2])
    (paid : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b))

/-- Fix the entire shift, including the convention on the unused bins,
before reading the sample or preparing its gates. -/
def binShift (b : B) (K : Region) (q : v.R b K.len) : GL (ι b) ℤ_[2] := by
  classical
  exact if h : Occupied v.p b ⟨K, q⟩ then d b _ h else 1

/-- Every repeated occurrence has the original change and angular value. -/
def UsesBins (shift : ∀ b (K : Region), v.R b K.len → GL (ι b) ℤ_[2])
    (notes : ℂ → ℝ → HodgeState.Flags ι v.R) : Prop :=
  ∀ b g (h : Occupied v.p b g), shift b g.r g.g = d b g h ∧
    ∀ θ, (v.reframe shift).marks notes arg θ b g.r g.g = placed (d b g h) (paid b g h θ)

/-- The equalities at the occupied bins preserve any extra data on
the given wires, including the issued letters and their chart. -/
theorem paid_at_bins [Arena.Facts] {N₀ : ℕ} {C : ℝ} (he : 0 < ε) (ok : Ready k v.m v.p)
    (angle : ∀ θ, arg θ = (v.ℓ.d : ℕ) * Complex.arg (θ false))
    (y : ℂ → a.c.fuel.A v.Y)
    (spec : SpecAt v.temp.width k (v.ℓ.S true) C (ε/32)
      (fun z α => v.m.sample v.temp.width (v.reads W direct z α)) y (Set.range arg))
    (bound : √(Nat.card v.m.src.J : ℝ) * (4 * Real.exp (-k/4)) ≤ ε/32 * √(Real.log k))
    (regular : ∀ θ b K q, ¬ Occupied v.p b ⟨K, q⟩ →
      let x := v.marks direct arg θ b K q
      x.Regular ∧ x.B.L < N₀)
    (cost : ∀ b (g : Bin v.R b) h θ, dist (recenter (v.marks direct arg θ b g.r g.g) W g.r)
      (recenter (paid b g h θ) W g.r) ≤ 4 * Real.exp (-k/4))
    (fits : ∀ b (g : Bin v.R b) h θ, let x := paid b g h θ
      x.Regular ∧ x.B.L < N₀) :
    ∃ notes : ℂ → ℝ → HodgeState.Flags ι v.R,
      let shift := v.binShift d
      let p := v.reframe shift
      Ready k p.m p.p ∧
      v.UsesBins arg d paid shift notes ∧
      (∀ θ b K q, let x := p.marks notes arg θ b K q
        x.Regular ∧ x.B.L < N₀) ∧
      SpecAt p.temp.width k (p.ℓ.S true) C (ε/16)
        (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y (Set.range arg) := by
  classical
  let full : Marks ι v.R := fun θ b K q =>
    if h : Occupied v.p b ⟨K, q⟩ then paid b _ h θ else v.marks direct arg θ b K q
  have close (θ b K q) : dist (recenter (v.marks direct arg θ b K q) W K)
      (recenter (full θ b K q) W K) ≤ 4 * Real.exp (-k/4) := by
    dsimp only [full]
    split
    · exact cost b ⟨K, q⟩ ‹_› θ
    · rw [dist_self]
      positivity
  have good (θ b K q) : (full θ b K q).Regular ∧ (full θ b K q).B.L < N₀ := by
    dsimp only [full]
    split
    · exact fits b ⟨K, q⟩ ‹_› θ
    · exact regular θ b K q ‹_›
  obtain ⟨ready, notes, onMarks, good', disk⟩ :=
    v.paid_notes W (v.binShift d) he ok direct full arg angle y spec bound close good
  refine ⟨notes, ready, ?_, good', disk⟩
  unfold UsesBins
  rintro b ⟨K, q⟩ h
  rw [onMarks]
  refine ⟨?_, fun θ => ?_⟩
  · simp only [binShift, dite_eq_left h]
  simp only [binShift, full, dite_eq_left h]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
