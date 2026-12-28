import SectionConjecture.LogBound.SeedEstimates.LandingPeriods
import SectionConjecture.LogBound.SeedEstimates.LeafPeriods
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-!
# Analyticity of the period of a comparison plan

An image is computed with a fixed right inverse on Betti spaces and
an inverse image with a fixed left inverse. Only the regular entries of
the de Rham arrows and the input periods need to vary analytically.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree MatrixAnalytic Filter Topology
open scoped LaurentSeries Matrix.Norms.Elementwise

variable {P : Type} {z : ℂ}

theorem analytic_inverse_period {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ℂ → GL ι ℂ) (h : AnalyticAt ℂ (fun t => (g t).val) z) :
    AnalyticAt ℂ (fun t => (g t)⁻¹.val) z :=
  (h.matrix_inv (g z).isUnit).congr (Eventually.of_forall fun t =>
    (Matrix.coe_units_inv (g t)).symm)

variable {R : Type} [CommRing R] [Tangent.Current]
    {φ : P → R →+* ℂ} {i : FI} {Y : P → PointComparison i}
    {F : ∀ (T : Type) [Field T], (R →+* T) → ModuleFlag T⸨X⸩ i}

theorem Plan.period_analytic (a : Plan φ i Y F) (p : ℂ → P)
    (ev : ∀ r, AnalyticAt ℂ (fun t => φ (p t) r) z)
    (input : ∀ u ∈ a.inputs, AnalyticAt ℂ (fun t => (u.shot (p t)).P.val) z) :
    AnalyticAt ℂ (fun t => (Y (p t)).P.val) z := by
  induction a with
  | fuel s => exact input s (List.mem_singleton_self _)
  | plus a b ha hb =>
    have l := ha (fun u hu => input u (List.mem_append_left _ hu))
    have r := hb (fun u hu => input u (List.mem_append_right _ hu))
    exact l.fromBlocks (analyticAt_const (v := 0)) (analyticAt_const (v := 0)) r
  | @map i j X Y _ _ f agree epi ih =>
    have hX := analytic_inverse_period (fun t => (X (p t)).P) (ih input)
    have hA : AnalyticAt ℂ (fun t => f.dr.map (φ (p t))) z :=
      analyticAt_matrix_iff.mpr fun i j => ev (f.dr i j)
    obtain ⟨C, hc⟩ := PeriodBound.right_complex f.betti epi
    have hY : AnalyticAt ℂ (fun t => (Y (p t)).P⁻¹.val) z := by
      refine ((hA.matrix_mul hX).matrix_mul (analyticAt_const (v := C))).congr ?_
      filter_upwards with t
      rw [PeriodBound.inverse_square (agree (p t)).P, Matrix.mul_assoc, hc, Matrix.mul_one]
    simpa only [inv_inv] using analytic_inverse_period (fun t => (Y (p t)).P⁻¹) hY
  | @comap i j X Y _ _ f agree mono ih =>
    have hA : AnalyticAt ℂ (fun t => f.dr.map (φ (p t))) z :=
      analyticAt_matrix_iff.mpr fun i j => ev (f.dr i j)
    obtain ⟨C, hc⟩ := PeriodBound.left_complex f.betti mono
    refine ((analyticAt_const (v := C)).matrix_mul ((ih input).matrix_mul hA)).congr ?_
    filter_upwards with t
    rw [(agree (p t)).P, ← Matrix.mul_assoc, hc, Matrix.one_mul]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
