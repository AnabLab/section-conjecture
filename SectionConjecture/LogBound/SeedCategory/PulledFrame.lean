import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFrames
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
import OAI.AlgebraicGeometry.ZilberPink.Availability.MetricData

/-!
# A flat boundary frame after any change of coefficients

For #2721, step 6c of the ordinary diagram in #3672. The application
uses power series over the generic field and the evaluation on an
ordinary coordinate ray. See Lemma `lem:gen` in `manuscript/trperiod.tex`,
lines 1129–1155, for transversality of the generated flag.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Transport

-- Clearing the inverse and multiplying once more by the determinant gives
-- an identity that also vanishes at marks where the frame is singular.
private theorem lower_iff {R A I : Type} [CommRing R] [CommRing A] [Fintype I] [DecidableEq I]
    (φ : R →+* A) (g ω dg : Matrix I I R) (r s : I) (unit : IsUnit (g.map φ)) :
    ((g.map φ)⁻¹ * (ω.map φ * g.map φ + dg.map φ)) r s = 0 ↔
      φ (g.det * (g.adjugate * (ω * g + dg)) r s) = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp unit
  rw [map_mul, φ.map_det]
  change _ ↔ (g.map φ).det * (φ.mapMatrix (g.adjugate * (ω * g + dg))) r s = 0
  rw [hd.mul_right_eq_zero, map_mul, φ.map_adjugate, map_add, map_mul,
    Matrix.nonsing_inv_apply _ hd, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Units.mul_right_eq_zero]
  rfl

/-- On the locus of invertible frames the differential identities hold
in the coefficient ring, even for a noninjective change of coefficients. -/
theorem pulled_frame [Tangent.Current] {n : FI} {Y : HodgeEstimate n}
    {d : ℕ} (h : Y.Good d) {A : Type} [CommRing A] (φ : Y.B.D.A →+* A)
    (unit : IsUnit ((sheet (B := Y.B) Y.g).map φ)) :
    FlatFrame Y.e ((sheet (B := Y.B) Y.g).map φ)
      (fun i => (diff i (sheet (B := Y.B) Y.g)).map φ)
      (fun j => (form Y.V j).map φ)
      (fun j i => (diff i (form Y.V j)).map φ) := by
  refine ⟨unit, ?_, ?_⟩
  · intro i j
    have eq := congrArg φ.mapMatrix (flat Y.c i j)
    simp only [map_add, map_mul] at eq
    exact eq
  intro i r s hrs
  let g := sheet (B := Y.B) Y.g
  apply (lower_iff φ g (form Y.V i) (diff i g) r s unit).mpr
  -- Prove the cleared identity on the face before applying φ.
  suffices hz : g.det * (g.adjugate * (form Y.V i * g + diff i g)) r s = 0 by
    rw [hz, map_zero]
  refine CurveDetection.hall_ext (S := Y.B.D) fun p => ?_
  obtain ⟨x, rfl⟩ := Y.B.D.surjective p
  change Y.B.D.eval x _ = Y.B.D.eval x 0
  rw [map_zero]
  by_cases u : IsUnit (g.map (Y.B.D.eval x))
  · exact (lower_iff (Y.B.D.eval x) g (form Y.V i) (diff i g) r s u).mp
      ((face_legal h.periodVariation Y.c h.adapts x u).lower i r s hrs)
  · have hd : Y.B.D.eval x g.det = 0 := by
      rw [RingHom.map_det]
      by_contra hn
      exact u ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
    rw [map_mul, hd, zero_mul]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
