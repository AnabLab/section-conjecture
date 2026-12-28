import SectionConjecture.LogBound.SeedEstimates.FixedPayment

/-!
# Retaining the marked visits in the paid sample

Trcal 193–311. The bin identities transport the data of each
wire with its actual letters, labels and initial chart. In particular
they do not choose a new family to witness the numerical estimates.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison MarkedCharts
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit Puiseux MovingGates
open Presentation CAT Seating Arena SeedCompilation Wire.Letters
open scoped Grid Alphabet UpperHalfPlane

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} {v : Moving ι k J ε}
    {arg : Spin → ℝ}
    {d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2]}
    {paid : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b)}
    {shift : ∀ b (K : Region), v.R b K.len → GL (ι b) ℤ_[2]}
    {notes : ℂ → ℝ → HodgeState.Flags ι v.R}
    (same : v.UsesBins arg d paid shift notes)

include same in
theorem UsesBins.at_slot (z : B × Fin v.N) :
    let g := v.p.bin z
    let h : Occupied v.p z.1 g := ⟨z.2, rfl⟩
    shift z.1 g.r g.g = d z.1 g h ∧
      selected v.p ((v.reframe shift).marks notes arg) z =
        placed (d z.1 g h) ∘ paid z.1 g h := by
  have hz := same z.1 (v.p.bin z) ⟨z.2, rfl⟩
  exact ⟨hz.1, funext hz.2⟩

include same in
/-- The exact tour input for the moving calibration on the line. -/
theorem UsesBins.tours {D : ℝ} {L det N : ℕ}
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))
    (letters : ∀ z, (v.r z).Letters)
    (walk : ∀ z (wet : (v.r z).Wet),
      let g := v.p.bin z
      let h : Occupied v.p z.1 g := ⟨z.2, rfl⟩
      let x := placed (d z.1 g h) ∘ paid z.1 g h
      (letters z).TourAt wet k v.temp.width D L det N
        (fun θ => inBand (band ι v.p z) (x θ))
        (fun θ => (labels (x θ) g.r).toEquiv)
        (fun θ => ChartStart E V z.1 (x θ))) :
    let p := v.reframe shift
    ∀ z (wet : (p.r z).Wet),
      let x := selected p.p (p.marks notes arg) z
      (letters z).TourAt wet k p.temp.width D L det N
        (fun θ => inBand (band ι p.p z) (x θ))
        (fun θ => (labels (x θ) (p.p.bin z).r).toEquiv)
        (fun θ => ChartStart E V z.1 (x θ)) := by
  intro p z wet
  have eq : selected p.p (p.marks notes arg) z = _ := (same.at_slot z).2
  rw [eq]
  exact walk z wet

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
