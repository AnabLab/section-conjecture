import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.TraceCharts.SheetAlgebras

/-!
# The path on the zero face of a root room

Trmark 155–174 and 187–220. At the cusp all differences with the
other holes are units already over the original base. Set the root
coordinate to zero there and then evaluate along the given path.
This constructs the path on the localized base of the room. Lifting
it to the finite étale level is a separate step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates Transport PeriodCalibration
open VolumeComparison Puiseux TraceCharts MarkedCharts PuiseuxBounds

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ}

/-- Lift all coordinates of the path to the zero face. No uniform
separation estimate along the path is needed. -/
theorem face_path (r : Room w.S.c w.M.F w.M.e) (hc : w.S.c ∈ w.S.C.holes)
    (π : unitInterval → w.S.A →+* ℂ) (hπ : ∀ f, Continuous fun t => π t f) :
    ∃ q : unitInterval → r.D →+* ℂ, (∀ f, Continuous fun t => q t f) ∧
      ∀ t, (q t).comp (algebraMap (Polynomial w.S.A) r.D) =
        Polynomial.eval₂RingHom (π t) 0 := by
  have clear : SheetAlgebras.ClearOver w.S.C w.S.c (RingHom.id w.S.A) :=
    fun i hi ne => w.S.C.sep _ hc _ hi ne.symm
  let face := SheetAlgebras.central r clear
  refine ⟨fun t => (π t).comp face, fun f => hπ (face f), fun t => RingHom.ext fun p => ?_⟩
  change π t (SheetAlgebras.central r clear (algebraMap (Polynomial w.S.A) r.D p)) =
    p.eval₂ (π t) 0
  rw [SheetAlgebras.central_algebraMap, Polynomial.eval₂_at_zero, Polynomial.eval₂_at_zero]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
