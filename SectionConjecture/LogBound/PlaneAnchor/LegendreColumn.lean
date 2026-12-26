import SectionConjecture.LogBound.CurveAnchor.LegendreComparison
import SectionConjecture.LogBound.PlaneAnchor.LegendreScale

/-!
# Algebraic normalization in the chosen Legendre sector
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients LegendreFamily
open SectionConjecture.LogBound.CurveAnchor.Legendre

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {X : Panel 2 (line E).H Ix}

theorem sector_residue (F : Frame X) :
    F.A.N * F.A.C.val = tatePeriod • (F.A.C.val * (-num 0)) := by
  rw [F.residue, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.mul_smul]
  rfl

/-- In any calibrated sector the determinant of the limiting matrix
retains the rational factor of the smooth determinant. -/
theorem sector_det (h : BettiBranches X) (hs : X.Sound) (F : Frame X) :
    ∃ q : ℚ, q ≠ 0 ∧ F.A.C.val.det = (q : ℂ) * tatePeriod := by
  refine limit_determinant h hs (l := high) F.A.mark F.A.C
    (fun z => F.A.C.inv * F.A.reg z) (fun z => z * tatePeriod) ?_ ?_
  · simpa using F.A.limit.const_mul F.A.C.inv
  filter_upwards [F.A.period] with z hz
  have eq : (1 + z • F.A.N) * F.A.C.val =
      F.A.C.val * (1 + (z * tatePeriod) • (-num 0)) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, sector_residue, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul, smul_smul]
  rw [hz, ← eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ F.A.C.val, F.A.C.val_inv,
    Matrix.mul_one]

/-- The invariant column specified by the rational turn has an algebraic
de Rham preimage, in exactly the marking of the sector. -/
theorem sector_column (h : BettiBranches X) (hs : X.Sound) (F : Frame X)
    (j k : Ix → ℚ) (hj : j ≠ 0) {a : ℚ} (ha : a ≠ 0)
    (turn : (F.T.val - 1) *ᵥ k = a • j) :
    ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧
      F.A.C.val *ᵥ (c • ![-(1 : ℂ)/3, 1]) = fun i => (j i : ℂ) := by
  obtain ⟨q, hq, d⟩ := sector_det h hs F
  apply normalize F.A.C hq d _ (sector_residue F) j k hj ha
  have e : (F.T.val - 1).map (algebraMap ℚ ℂ) = F.A.N := by
    rw [Matrix.map_sub _ (map_sub _), F.rational, Matrix.map_one _ (map_zero _) (map_one _)]
    abel
  rw [← e]
  funext i
  have hmap := (algebraMap ℚ ℂ).map_mulVec (F.T.val - 1) k i
  rw [turn, Pi.smul_apply, smul_eq_mul, map_mul] at hmap
  exact hmap.symm

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
