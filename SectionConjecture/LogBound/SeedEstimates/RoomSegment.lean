import SectionConjecture.LogBound.SeedEstimates.RoomFace

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates Transport PeriodCalibration MarkedSystems
open VolumeComparison Puiseux TraceCharts MarkedCharts PuiseuxBounds

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ}

/-- Lift the passive segment on the zero face of a prescribed room,
with the prescribed closed sheet and the prescribed stationary endpoint. -/
theorem room_segment (r : Room w.S.c w.M.F w.M.e) (hc : w.S.c ∈ w.S.C.holes)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    {B : Type} [CommRing B] (j : r.D →+* B) (b : B →+* ℂ)
    (π : unitInterval → w.S.A →+* ℂ) (cont : Continuous π)
    (start : π 0 = σ.comp w.M.q)
    (finish : (b.comp j).comp (algebraMap (Polynomial w.S.A) r.D) =
      Polynomial.eval₂RingHom (π 1) 0) :
    ∃ p : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) (b.comp j),
      ∀ t, (p t).comp (algebraMap (Polynomial w.S.A) r.D) =
        Polynomial.eval₂RingHom (π t) 0 := by
  obtain ⟨q, hq, eq⟩ := face_path (w := w) r hc π (continuous_points.mp cont)
  have h0 : q 0 = (σ.comp δ).comp (algebraMap r.D r.E) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (shade w.S.C w.S.c w.M.e))
    rw [eq, start, RingHom.comp_assoc, RingHom.comp_assoc,
      show (algebraMap r.D r.E).comp (algebraMap (Polynomial w.S.A) r.D) = r.rail from rfl,
      show δ.comp r.rail = _ from hδ]
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  have h1 : q 1 = b.comp j :=
    IsLocalization.ringHom_ext (Submonoid.powers (shade w.S.C w.S.c w.M.e))
      (by rw [eq, finish])
  exact ⟨⟨⟨q, continuous_points.mpr hq⟩, h0, h1⟩, eq⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
