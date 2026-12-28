import SectionConjecture.LogBound.SeedEstimates.IssuedRows

/-!
# Deliver the paid tours at the given rows of the observed chart

Trmark 155–220 and trcal 114–189. On the original enumeration, keep one
family of letters that works for every measured grade and every wet
reading. The row family of the chart is supplied by equality.
-/
set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Wire.Letters Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (u : ∀ b g h, (w b g h).Letters)
    {k D H c t M D₁ : ℝ} {m n₀ jets h L det N : ℕ}
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))

/-- The same letters serve all payments on the observed row family. -/
theorem rowFamily.deliver (r : Family ι p ℓ σ) (read : r = rowFamily p w u)
    {depth : ℕ} (issue : ∀ b g occ, (w b g occ).Issued k D H c t M m n₀ jets)
    (holes : ∀ b g occ, (w b g occ).S.C.holes.card ≤ h)
    (deep : ∀ b g occ, depth ≤ (w b g occ).C) :
    Nonempty (∀ z, (r z).Issued k D H c t M m n₀ jets) ∧
    (∀ z, (r z).S.C.holes.card ≤ h) ∧ (∀ z, depth ≤ (r z).C) ∧
    ∃ letters : ∀ z, (r z).Letters, ∀ (width : ℝ) (x : Marks ι R),
      SlotTours p w u E V k width D₁ L det N x →
      ∀ z (wet : (r z).Wet),
        let y := selected p x z
        (letters z).TourAt wet k width D₁ L det N
          (fun θ => inBand (band ι p z) (y θ))
          (fun θ => (labels (y θ) (p.bin z).r).toEquiv)
          (fun θ => ChartStart E V z.1 (y θ)) := by
  subst r
  obtain ⟨issued, small, long⟩ := rowFamily.issued p w u issue holes deep
  exact ⟨issued, small, long, rowLetters p w u, fun _ _ tours => tours⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
