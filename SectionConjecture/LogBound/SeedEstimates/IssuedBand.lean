import SectionConjecture.LogBound.SeedEstimates.OrdinaryBand

/-!
# The actual wire on the measured band

Trcal 114–189, 207–312. Put the issued wire and letters in the
enumeration of the band before the tours, keeping the orders and
both permutations. Only two subsingleton instances change.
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
    (b : TensorBand) [e : DecidableEq b.n] [f : Fintype b.n]

local notation "ord" => TensorBand.mk (Groups.FI.of b.n) b.R

/-- Keep the wire with its table of operators and letters. -/
def wireOnBand (w : Wire (ord) ℓ σ) (u : w.Letters) : Σ r : Wire b ℓ σ, r.Letters := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact ⟨w, u⟩

variable (w : Wire ⟨Groups.FI.of b.n, b.R⟩ ℓ σ) (u : w.Letters)

theorem wireOnBand.issued (issued : w.Issued k D H c t M m n₀ jets) :
    let r : Wire b ℓ σ := (wireOnBand b w u).1
    Nonempty (r.Issued k D H c t M m n₀ jets) ∧
    r.S.C.holes.card = w.S.C.holes.card ∧ r.C = w.C := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact ⟨⟨issued⟩, rfl, rfl⟩

theorem wireOnBand.tours
    (initial : Smooth b.n → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (d : GL b.n ℤ_[2]) (v : Spin → Smooth b.n)
    (tours : ∀ wet, let x := placed d ∘ v
      u.TourAt wet k temp.width D₁ L det N x
        (fun θ => (labels (x θ) b.R).toEquiv) (fun θ => initial (x θ))) :
    ∀ wet : (wireOnBand b w u).1.Wet, let x := placed d ∘ v
      (wireOnBand b w u).2.TourAt wet k temp.width D₁ L det N (fun θ => inBand b (x θ))
        (fun θ => (labels (x θ) b.R).toEquiv) (fun θ => initial (x θ)) := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact tours

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
