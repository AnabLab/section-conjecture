import SectionConjecture.LogBound.SeedEstimates.PaidGrade

/-!
# One payment for repeated occurrences of the same region and grade

Trcal 114–189. It suffices to pay at each slot of the original plan.
The selection over occupied bins then gives a single change of marking
and a single paid value for all slots reading that bin.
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

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {k : ℝ} {temp : Therm}
    {D H c t M D₁ : ℝ} {m n₀ jets h L det N : ℕ}
variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {a : ThermalData k} (W : GridW a temp)
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))

theorem pay_occurrences {depth : ℕ} (direct : Marks ι R)
    (regular : ∀ θ b K q, let x := direct θ b K q
      x.Regular ∧ x.B.L < N)
    (slot : ∀ z : B × Fin n,
      PaidGrade W ℓ σ D H c t M D₁ m n₀ jets h depth L det N (p.bin z).r
        (selected p direct z) (ChartStart E V z.1)) :
    ∃ (r : Family ι p ℓ σ) (u : ∀ z, (r z).Letters),
      Nonempty (∀ z, (r z).Issued k D H c t M m n₀ jets) ∧
      (∀ z, (r z).S.C.holes.card ≤ h) ∧ (∀ z, depth ≤ (r z).C) ∧
      ∃ (shift : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2]) (paid : Marks ι R),
        (∀ θ b K q, let x := paid θ b K q
          x.Regular ∧ x.B.L < N) ∧
        (∀ θ b K q, dist (recenter (direct θ b K q) W K)
          (recenter (paid θ b K q) W K) ≤ 4 * Real.exp (-k/4)) ∧
        ∀ z (wet : (r z).Wet),
          let x := selected p (fun θ b K q => placed (shift b K q) (paid θ b K q)) z
          (u z).TourAt wet k temp.width D₁ L det N
            (fun θ => inBand (band ι p z) (x θ))
            (fun θ => (labels (x θ) (p.bin z).r).toEquiv)
            (fun θ => ChartStart E V z.1 (x θ)) := by
  refine pay_page p W E V direct regular ?_
  rintro b g ⟨i, rfl⟩
  exact slot ⟨b, i⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
