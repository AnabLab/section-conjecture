module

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
# Legendre calibration on the marked geometric family

Adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), under lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/.
The proofs in IntegralComparison.lean, LegendreBranches.lean, LegendrePeriods.lean
and LegendreExistence.lean are combined here to retain the integral marking,
the de Rham frame and the period comparison of the same geometric family.
The extra data are needed for arithmetic transport at the split cubic.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open _root_.AlgebraicGeometry Cell Module IteratedPeriods

section

open GradedPolarizationLaws

variable [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation]
  [Frames.PeriodBC] [HBFinite]

/-- The period comparison and its two geometric changes of frame. -/
private lemma marked_panel {H : Hall} {ι : Type} {B : RationalPrincipalOpen ι}
    {n : Type} [DecidableEq n] [Fintype n]
    (X : CohomologyFamily B) (cal : CalibratedFamily X) (e : X.Frame n)
    {d : B.R →+* H.A} {Y : Cell (SchFT H.A)}
    {f : Along Y X.cell (Sp.map d)} (hf : f.IsCart) :
    ∃ (Q : Panel 2 H n) (b : X.Sheet n (spot d)) (m : Marking H n Y X.d)
        (e' : Basis n H.A (Y.HN X.d)),
      Compatible Y ∧ m.Lattice ∧ m.DefinesPeriodFrame e' Q ∧
      (∀ j, e' j = f.pullN X.d (e j)) ∧
      (∀ s j, f.pullB ℚ X.d (spot_eq d s) (b.b s j) = m.b s j) ∧
      Q.Sound ∧ ∀ s, (Q.P s)⁻¹ = X.comparison e (b.b s) := by
  have h := (GradedPolarizationLaws.compact X.cell X.good.smooth X.good.projective).pull hf
  obtain ⟨b,m,lat,hm⟩ := marked X cal e hf h
  obtain ⟨e',he⟩ := cal.frame e f hf (by simp)
  obtain ⟨Q,hQ,-⟩ := MarkedGeneratorLaws.panel 2 h m e'
  refine ⟨Q,b,m,e',h,lat,hQ,he,hm,GriffithsVariation.sound h hQ,fun s => ?_⟩
  let g := Sp.map (H.eval s)
  have hg := Y.isCart_bc g
  have eg : g.pt (Sp.pt (.id ℂ)) = H.seat (H.loc s) := Geo.hol_pt_comp rfl
  obtain ⟨r,hb,hd,eq⟩ := FitsPeriod.exists_frames (hQ.period s) hg eg
  rw [eq, inv_inv]
  change (r.arch ⊤).P = (X.realization e (b.b s)).P
  refine congrArg Groups.RSys.P <| (cal.well _).arch (hg.comp' hf _ (Sp.map_comp ..).symm)
    (x := spot d s) (h := (B.evaluate_ofHom ((H.eval s).comp d)).symm) ⟨fun j => ?_, fun j => ?_⟩
  · rw [← hd, he, Along.pullN_comp']
  · rw [← hb, Along.pullB_comp' _ _ eg (spot_eq d s), hm]

end

open IteratedPeriods.Legendre

/-- The calibrated coefficient acts on the actual integral marking of the
Legendre family pulled back by the square map. Its Betti and de Rham frames
are those giving the comparison branches. -/
public theorem calibrated_marked (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ (X : Panel 2 (line E).H Ix) (V : Coeff (line E).H Ix),
      BettiBranches X ∧ IsLegendre X ∧ Spec V ∧
      V.P = X.P ∧ V.toArithmeticSystem = X.toArithmeticSystem ∧
      ∃ d : Geometry.R →+* (line E).H.A, d Geometry.t = (line E).X () ^ 2 ∧
      let Y := Geometry.F.cell.bch (Sp.map d)
      let f := Geometry.F.cell.bc (Sp.map d)
      ∃ (m : Marking (line E).H Ix Y Geometry.F.d)
        (e' : Basis Ix (line E).H.A (Y.HN Geometry.F.d)),
        Compatible Y ∧ m.Lattice ∧ m.DefinesArithmeticTransport V.toArithmeticSystem ∧
        m.DefinesPeriodFrame e' X ∧
        ∃ (e : Geometry.Frame) (u : C((line E).H.Mark, Geometry.line.domain))
          (b : Geometry.F.Sheet Ix u)
          (hu : ∀ s, (Sp.map d).pt ((line E).H.seat ((line E).H.loc s)) =
            Geometry.line.toPoint (u s)),
          Geometry.ChartModel e ∧ (∀ s, (u s).val () = coord s ^ 2) ∧
          (∀ j, e' j = f.pullN Geometry.F.d (e j)) ∧
          (∀ s j, f.pullB ℚ Geometry.F.d (hu s) (b.b s j) = m.b s j) ∧
          ∀ s, (X.P s)⁻¹ = Geometry.F.comparison e (b.b s) := by
  let cal := Geometry.CalibrationDictionary.holds
  let sol := LocalSolutions.holds
  obtain ⟨e,he⟩ := cal.frame
  obtain ⟨d,hd⟩ := has_map E
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := GriffithsVariation.holds
  let := Cell.Frames.PeriodBC.assembled
  let := Cell.HBFinite.assembled
  obtain ⟨X,b,m,e',hc,lat,hX,hn,hm,hs,hp⟩ :=
    marked_panel Geometry.F cal.cal e (Geometry.F.cell.isCart_bc (Sp.map d))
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
  refine ⟨X,V,br,hx,⟨good,wt,gr,?_,?_⟩,per,ar,d,hd,m,e',hc,lat,?_,hX,
    e,_,b,GradedPolarizationLaws.spot_eq d,he,par,hn,hm,hp⟩
  · exact LegendreFamily.cross good (ar.symm ▸ hx.hasTransvection)
  · simp_rw [per]
    exact hx.growth
  · rw [ar]
    exact hX.toDefinesArithmeticTransport

/-- The same calibrated panel supplies the periods and the arithmetic
transports, as well as all the properties of the Legendre coefficient. -/
public theorem calibrated (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ (X : Panel 2 (line E).H Ix) (V : Coeff (line E).H Ix),
      BettiBranches X ∧ IsLegendre X ∧ Spec V ∧
      V.P = X.P ∧ V.toArithmeticSystem = X.toArithmeticSystem := by
  obtain ⟨X,V,br,hx,spec,per,ar,_⟩ := calibrated_marked E
  exact ⟨X,V,br,hx,spec,per,ar⟩

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
