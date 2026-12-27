module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TangentResidue
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Horizontality of the ordinary residue and detector

At the boundary the residue intertwines the periods with a constant
complex multiple of the rational logarithm. Test this square on plots
and contract with any derivation of the generic field.

Compare OAI FlagGeneration/GeometricDetection/BoundaryFlatness and
MarkedSystems/ComparisonDerivative. For #2721, #3672, trperiod 1129–1155.
-/

set_option autoImplicit false

public noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration HodgeMetric Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials
open Matrix KaehlerDifferential

variable {H S : Hall} {I J K : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] [Field K] [CharZero K]

/-- The Betti matrix can be any constant complex matrix. -/
theorem horizontal_of_constant {V : Panel 2 H I} {X : Panel 2 H J}
    (v : V.Fits V.conn) (x : X.Fits X.conn) (ρ : H.A →+* K)
    (R : Matrix J I H.A) (M : Matrix J I ℂ)
    (h : ∀ y, (X.P y).val * R.map (H.eval y) = M * (V.P y).val) :
    Horizontal (V.matrix ρ) (X.matrix ρ) (R.map ρ) := by
  have f : rightMulDifferentials X.conn R + R.map (D ℚ H.A) =
      leftMulDifferentials R V.conn := by
    ext i j
    apply sub_eq_zero.mp
    apply Plot.detect
    intro g
    rw [_root_.map_sub, sub_eq_zero]
    refine congrArg (fun Z : Matrix J I ℂ => Z i j)
      (show (_ + R.map (D ℚ H.A)).map g.hit = (leftMulDifferentials R V.conn).map g.hit from ?_)
    rw [Panel.map_add_forms, Panel.map_lmul, Panel.map_rmul]
    exact Velocity.action (V := V) (W := X) (A := V.conn.map g.hit) (B := X.conn.map g.hit)
      (g := g) (v g) (x g) R M h
  intro d
  have e := congrArg (·.map (impulse ρ d)) f
  rw [Panel.map_add_forms, Panel.map_lmul, Panel.map_rmul] at e
  rw [show (R.map ρ).map d = (R.map (D ℚ H.A)).map (impulse ρ d) from
    Matrix.ext fun _ _ => (impulse_D ..).symm]
  exact e

variable [Tangent.Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {b : NearbyMark B} {V : PeriodVariation B I}

private def faceForm (V : PeriodVariation B I) : Matrix I I Ω[B.D.A⁄ℚ] :=
  Matrix.of fun r s =>
    ∑ i, B.base.ψ (V.ω (some i) r s) • D ℚ B.D.A (B.face.X i)

private theorem fit_face (c : BoundaryVariation b V) : c.panel.Fits (faceForm V) := by
  intro g r s
  have eq : (faceForm V).map g.hit = V.boundaryEval g := by
    ext
    simp only [faceForm, map_apply, of_apply, map_sum, map_smulₛₗ, PeriodVariation.boundaryEval,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [eq]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (c.fits g) r) s

/-- The boundary one-form gives the panel connection in the original frame. -/
theorem boundary_fits (c : BoundaryVariation b V) : c.panel.Fits c.panel.conn := by
  rw [(fit_face c).conn]
  exact fit_face c

/-- The connection on the pulled-back detector uses the same coefficients
as the coordinate rays, contracted against the base derivation. -/
theorem detector_matrix (j : Pass H B.D) (c : BoundaryVariation b V)
    (f : Pass S H) (ρ : S.A →+* K) (δ : Derivation ℚ K K) :
    ((c.panel.pull j).pull f).matrix ρ δ =
      ∑ i, δ (ρ (f.ψ (j.ψ (B.face.X i)))) •
        (V.ω (some i)).map (ρ.comp (f.ψ.comp (j.ψ.comp B.base.ψ))) := by
  rw [Panel.matrix, (((fit_face c).pull j).pull f).conn]
  ext
  simp only [map_apply, faceForm, of_apply, map_sum, map_smulₛₗ, forms_D, impulse_D,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.comp_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Both inputs to the horizontal quotient on the same pullback of the
detector. Use `ρ = D.val` for a generic marked desk D. -/
theorem detector_horizontal (j : Pass H B.D) (c : BoundaryVariation b V)
    {X : Panel 2 H J} (π : (c.panel.pull j).Map X) (x : X.Sound)
    (f : Pass S H) (ρ : S.A →+* K) :
    let A := ((c.panel.pull j).pull f).matrix ρ
    Horizontal A A (((pulledResidue j V).map f.ψ).map ρ) ∧
    Horizontal A ((X.pull f).matrix ρ) ((π.pull f).dR.map ρ) := by
  have v := ((boundary_fits c).pull j).pull f
  have fit : ((c.panel.pull j).pull f).Fits ((c.panel.pull j).pull f).conn := by
    rw [v.conn]
    exact v
  constructor
  · refine horizontal_of_constant fit fit ρ _ ((2 * Real.pi * Complex.I : ℂ)⁻¹ • c.nc) ?_
    intro y
    rw [f.eval_matrix]
    exact pulledResidue_spin j c (f.lift y)
  · exact horizontal_of_constant fit (x.pull f).conn ρ _ _ (π.pull f).comm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

end
