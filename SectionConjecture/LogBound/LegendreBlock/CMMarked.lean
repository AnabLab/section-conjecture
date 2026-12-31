module

import all SectionConjecture.LogBound.PlaneAnchor.CalibratedLegendre
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreBranches
import all OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreBranches
import all OAI.AlgebraicGeometry.ZilberPink.Coefficients.IntegralComparison
import all OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePeriods
import all OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendrePolarization
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateLegendre
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspTransvection
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Calibration
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-!
# Calibrate in a prescribed geometric Legendre frame

Fxstart 10–26. Retain the given de Rham frame, the actual Betti sheet
and the transport of the same integral marking. A choice of frame with
a specified Hodge line can now be made before choosing the system.

Adapted from PlaneAnchor/CalibratedLegendre.lean and openai/math,
commit 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/LegendreExistence.lean.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.CMMarked

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open _root_.AlgebraicGeometry Cell Module IteratedPeriods
open IteratedPeriods.Legendre

/-- In a prescribed chart model, the calibrated periods and arithmetic
action are read in the same sheet. The final equality is stated on the
coefficient itself, so no change of marking is needed at a CM point. -/
public theorem calibrated (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (e : Geometry.Frame) (he : Geometry.ChartModel e) :
    ∃ (X : Panel 2 (line E).H Ix) (V : Coeff (line E).H Ix),
      BettiBranches X ∧ IsLegendre X ∧ LegendreFamily.Spec V ∧
      V.P = X.P ∧ V.toArithmeticSystem = X.toArithmeticSystem ∧
      ∃ (d : Geometry.R →+* (line E).H.A),
        d Geometry.t = (line E).X () ^ 2 ∧
        ∃ (m : GeometricFamilies.Marking (line E).H Ix
              (Geometry.F.cell.bch (Sp.map d)) Geometry.F.d)
          (u : C((line E).H.Mark, Geometry.line.domain)) (b : Geometry.F.Sheet Ix u)
          (hu : ∀ s, (Sp.map d).pt ((line E).H.seat ((line E).H.loc s)) =
            Geometry.line.toPoint (u s)),
          m.Lattice ∧ m.DefinesArithmeticTransport V.toArithmeticSystem ∧
          (∀ s, (u s).val () = coord s ^ 2) ∧
          (∀ s j, (Geometry.F.cell.bc (Sp.map d)).pullB ℚ Geometry.F.d (hu s)
            (b.b s j) = m.b s j) ∧
          ∀ s, (V.P s)⁻¹ = Geometry.F.comparison e (b.b s) := by
  let cal := Geometry.CalibrationDictionary.holds
  let sol := LocalSolutions.holds
  obtain ⟨d,hd⟩ := has_map E
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := GriffithsVariation.holds
  let := Cell.Frames.PeriodBC.assembled
  let := Cell.HBFinite.assembled
  obtain ⟨X,b,m,_,_,lat,hX,_,hm,hs,hp⟩ :=
    PlaneAnchor.LegendreScale.marked_panel Geometry.F cal.cal e (Geometry.F.cell.isCart_bc (Sp.map d))
  have par (s : (line E).H.Mark) :
      (GradedPolarizationLaws.spot d s).val () = coord s ^ 2 := by
    change (line E).H.eval s (d Geometry.t) = _
    rw [hd, map_pow]
  have br : BettiBranches X := by
    intro s
    simp_rw [← par, hp]
    exact match_sheet b e he s
  obtain ⟨hi,hb⟩ := BettiMarkingLaws.integral hX.toDefinesArithmeticTransport lat
  have hx : IsLegendre X :=
    ⟨hs, hi, hb, br.det periodRecovery hs,
      fun s => orient sol cal.markings.pointwise (br.comp s),
      br.der sol cal.markings.pointwise⟩
  obtain ⟨V, good, ar, per, wt, gr⟩ := hx.coeff hx.moderate
  have := OAI.NumberTheory.Transcendence.Resolution.assembled
  refine ⟨X, V, br, hx, ⟨good, wt, gr, ?_, ?_⟩, per, ar, d, hd, m, _, b,
    GradedPolarizationLaws.spot_eq d, lat, ?_, par, hm, ?_⟩
  · exact LegendreFamily.cross good (ar.symm ▸ hx.hasTransvection)
  · simp_rw [per]
    exact hx.growth
  · rw [ar]
    exact hX.toDefinesArithmeticTransport
  · rw [per]
    exact hp

end SectionConjecture.LogBound.LegendreBlock.CMMarked
