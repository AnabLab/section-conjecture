import SectionConjecture.LogBound.SeedEstimates.IssuedBand
import SectionConjecture.LogBound.SeedEstimates.LetterTable
import SectionConjecture.LogBound.PriceChange.OrdinaryReading

/-!
# Read the same letter table in the selected band

Trmark 155–220 and trchoice 348–425. Pass from an occupied bin
to a slot carrying that bin. The coordinate identification precedes
the new branch, embedding, depths and phases.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Wire.Letters Matrix
open scoped Grid Alphabet

/-- Writing the issued permutations and taking the slot commute with
a change of reading. Both axes are preserved by the same equivalence. -/
theorem wireOnBand.reread {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (b : TensorBand) [e : DecidableEq b.n] [f : Fintype b.n]
    (w : Wire ⟨Groups.FI.of b.n, b.R⟩ ℓ σ)
    (a : LetterTable ⟨Groups.FI.of b.n, b.R⟩ w.M.G w.r.n) :
    let r := (wireOnBand b (LetterTable.write w a) (LetterTable.letters w a)).1
    ∃ τ : r.A ≃ w.A, ∃ axes : ∀ t, τ (r.axis t) = w.axis t,
      ∀ (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
        (W : w.A → ℝ) (hW : ∀ t, W (w.axis t) = ℓ'.S t) (phase : w.A → Circle),
      let w' := w.reread ℓ' σ' hd W hW phase
      r.reread ℓ' σ' hd (W ∘ τ) (fun t => (congrArg W (axes t)).trans (hW t)) (phase ∘ τ) =
        (wireOnBand b (LetterTable.write w' a) (LetterTable.letters w' a)).1 := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  intro r
  exact ⟨Equiv.refl w.A, fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
