import SectionConjecture.LogBound.ArcGates.Transition
import SectionConjecture.LogBound.SeedCategory.DetectorPair
import SectionConjecture.LogBound.SeedEstimates.DetectorHorizontal
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ArcFiltration
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFrames
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ChainRule

/-!
# Transversality for an actual ordinary ray

For #2721, step 6d of the ordinary diagram, doubt 2 in #3672.
The second input is the first-jet identity on this face after
substituting the prescribed coordinate line. See trperiod 1129–1157.

This follows the formal transport argument of openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2, in
`lean/OAI/AlgebraicGeometry/ZilberPink/FlagGeneration/GeometricDetection/ArcFiltration.lean`.
Here the chain rule is applied to the actual line on the face, and
the constant coefficient gives the original pulled panel connection.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped PowerSeries LaurentSeries

/-- The coefficient derivations act on the centre and on the slope.
The induced connection at the centre is the actual pulled panel matrix. -/
theorem Ray.griff_of_flat [Tangent.Current] {X : SystemData} {n : FI}
    {Y : HodgeEstimate n} {w : DetectorData X Y}
    {H : Hall} {f : Pass H X.X.H} {a : Y.ι} {c : H.A} (r : Ray w f a c)
    {K : Type} [Field K] [CharZero K] (ψ : H.A →+* K)
    (ready : (r.active K ψ).Ready)
    (legal : let φ := (PowerSeries.map ψ).comp r.line
             FlatFrame Y.e ((sheet (B := Y.B) Y.g).map φ)
               (fun i => (diff i (sheet (B := Y.B) Y.g)).map φ)
               (fun j => (form Y.V j).map φ)
               (fun j i => (diff i (form Y.V j)).map φ))
    (D : Option (Derivation ℚ K K)) :
    (r.active K ψ).F.Griff (covL (((Y.c.panel.pull w.j).pull f).matrix ψ) D) := by
  let φ := (PowerSeries.map ψ).comp r.line
  let t (i : Y.ι) := φ (Y.B.face.X i)
  let W (i : Y.ι) := (form Y.V i).map φ
  -- Contract the connection with the velocity of every face coordinate.
  let R (T : Derivation ℚ K⟦X⟧ K⟦X⟧) := ∑ i, T (t i) • W i
  have chain (T : Derivation ℚ K⟦X⟧ K⟦X⟧) (A : Sq n Y.B.D.A) :
      (A.map φ).map T = ∑ i, T (t i) • (diff (B := Y.B) i A).map φ := by
    ext u v : 1
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diff]
    rw [Y.B.face.chain φ T]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have low (T : Derivation ℚ K⟦X⟧ K⟦X⟧) :
      (framed (r.active K ψ).G Y.e).Griff (cov T (R T)) :=
    legal.lowers T (fun i => T (t i)) (chain T (sheet (B := Y.B) Y.g))
  have speed : R dsA = (r.active K ψ).ω := by
    unfold R
    rw [Finset.sum_eq_single a]
    · have h : dsA (t a) = PowerSeries.C (ψ c) := by
        change PowerSeries.derivative (R := K) (PowerSeries.map ψ (r.line _)) = _
        simp [r.along, Derivation.leibniz]
      rw [h]
      rfl
    · intro i _ hi
      have h : dsA (t i) = 0 := by
        simp only [t, φ, RingHom.comp_apply, r.fixed i hi, PowerSeries.map_C, dsA_C]
      rw [h, zero_smul]
    · simp
  cases D with
  | none =>
    apply (r.active K ψ).arc ready
    rw [← speed]
    exact low dsA
  | some δ =>
    have atCentre (b : Y.B.D.A) :
        PowerSeries.constantCoeff (φ b) = ψ (f.ψ (w.j.ψ b)) := by
      have h := DFunLike.congr_fun r.init b
      simp only [RingHom.comp_apply] at h
      exact (ArcGates.constantCoeff_map' ψ (r.line b)).trans (congrArg ψ h)
    have centre : (R (baseA δ)).map PowerSeries.constantCoeff =
        ((Y.c.panel.pull w.j).pull f).matrix ψ δ := by
      rw [detector_matrix]
      ext i j : 1
      simp only [R, W, t, form, sheet, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, constantCoeff_baseA,
        atCentre, RingHom.comp_apply]
    rw [covL, ← centre]
    -- The base derivation also acts on the slope. Use its commutation
    -- with the arc derivative on each whole coordinate series.
    refine (r.active K ψ).base ready δ _ (low _) ?_
    rw [← speed]
    exact legal.mixed (baseA δ) dsA (fun i => baseA δ (t i)) (fun i => dsA (t i))
      (fun j => chain _ (form Y.V j)) (fun j => chain _ (form Y.V j))
      (fun i => (dsA_baseA δ (t i)).symm)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
