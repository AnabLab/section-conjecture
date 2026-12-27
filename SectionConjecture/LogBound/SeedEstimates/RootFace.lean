import SectionConjecture.LogBound.SeedEstimates.PlacedWire

/-!
# The horizontal restriction of a normalized root chart

Restrict at zero in the power series ring of the normalization.
The functions on the punctured line can have poles there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux MovingGates LocalSplitting

variable {S : Bottom} {U : Coords S} {M : MarkedChart S} (L : M.RoomLift U)

private abbrev inj (U : Coords S) : Fin (U.g + 1) ↪ U.Var := ⟨some, Option.some_injective _⟩

/-- The zero-root fibre of the normalized chart. -/
def faceIdeal : Ideal L.r.E := Ideal.span {L.r.rail Polynomial.X}

/-- Evaluate on the regular side of the root chart, omitting only the
root variable. This retains every horizontal Taylor coefficient. -/
def faceTaylor : (L.r.E ⧸ L.faceIdeal) →+* MvPowerSeries (Fin (U.g + 1)) qbar :=
  Ideal.Quotient.lift L.faceIdeal ((MvPowerSeries.killCompl (inj U)).toRingHom.comp L.δ) (by
    change L.faceIdeal ≤ RingHom.ker ((MvPowerSeries.killCompl (inj U)).toRingHom.comp L.δ)
    rw [faceIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change MvPowerSeries.killCompl (inj U) ((L.δ.comp L.r.rail) Polynomial.X) = _
    rw [L.lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact MvPowerSeries.killCompl_X_eq_zero (by rintro ⟨i, hi⟩; cases hi))

/-- On the common base this is the original Taylor lift. -/
theorem faceTaylor_base (x : S.A) :
    L.faceTaylor (Ideal.Quotient.mk L.faceIdeal (L.r.rail (Polynomial.C x))) = U.taylor M.q x := by
  change MvPowerSeries.killCompl (inj U) ((L.δ.comp L.r.rail) (Polynomial.C x)) = _
  rw [L.lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  exact MvPowerSeries.killCompl_rename_app (e := inj U) _

/-- The marked centre before adjoining the pole. -/
theorem faceTaylor_centre (x : L.r.E) :
    MvPowerSeries.constantCoeff (L.faceTaylor (Ideal.Quotient.mk L.faceIdeal x)) =
      MvPowerSeries.constantCoeff (L.δ x) := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.killCompl (inj U) (L.δ x)) = _
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_killCompl]
  simp

/-- Insert a zero exponent for the pole, so that one can use the
same substitution as on the original wire. -/
def faceSeries : (L.r.E ⧸ L.faceIdeal) →+* Puiseux U.Var qbar :=
  (sew U.Var qbar).comp
    ((MvPowerSeries.rename (R := qbar) (some : Fin (U.g + 1) → U.Var)).toRingHom.comp L.faceTaylor)

theorem faceSeries_base (x : S.A) :
    L.faceSeries (Ideal.Quotient.mk L.faceIdeal (L.r.rail (Polynomial.C x))) =
      U.baseSeries M.q x := by
  rw [faceSeries, RingHom.comp_apply, RingHom.comp_apply, L.faceTaylor_base]
  rfl

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
