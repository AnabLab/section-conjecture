import SectionConjecture.LogBound.ArcGates.Transition
import SectionConjecture.LogBound.SeedCategory.DetectorPair
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Rescaling
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Detection

/-!
# Doubling on ordinary detector rays

For #2721 and #3672, doubt 2. The presentations of the two rays may
live on different principal opens. Their restrictions to the original
centre agree and their slopes are in one field.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

/-- Use the same detector but allow a different open at every slope. -/
theorem doubles_of_rays [Tangent.Current]
    {X : SystemData} {n : FI} {Y : HodgeEstimate n} {w : DetectorData X Y}
    {K : Type} [Field K] [CharZero K]
    (ρ : X.X.H.A →+* K) (F : K → ModuleFlag K⸨X⸩ n)
    (rays : ∀ b : K, ∃ (H : Hall) (f : Pass H X.X.H) (ψ : H.A →+* K) (c : H.A)
      (r : Ray w f w.t c),
      ψ.comp f.ψ = ρ ∧ ψ c = b ∧ F b = (r.active K ψ).F) :
    Doubles F := by
  intro b i v
  obtain ⟨H, f, ψ, c, r, hρ, hc, hF⟩ := rays b
  obtain ⟨H', f', ψ', c', r', hρ', hc', hF'⟩ := rays (2 * b)
  have centre (x : X.X.H.A) : ψ' (f'.ψ x) = ψ (f.ψ x) :=
    DFunLike.congr_fun (hρ'.trans hρ.symm) x
  -- Compare on the original face after both coefficient maps have landed in K.
  have lines : (PowerSeries.map ψ').comp r'.line =
      (PowerSeries.rescale (2 : K)).comp ((PowerSeries.map ψ).comp r.line) := by
    apply Y.B.face.ext_ring
    · intro k
      simp only [RingHom.comp_apply, r'.constants, r.constants, PowerSeries.map_C,
        centre, ArcGates.rescale_C']
    · intro a
      by_cases ha : a = w.t
      · subst a
        simp only [RingHom.comp_apply, r'.along, r.along, map_add, map_mul, PowerSeries.map_C,
          PowerSeries.map_X, centre, hc', hc, ArcGates.rescale_C', PowerSeries.rescale_X]
        rw [mul_comm (PowerSeries.C (2 : K)) PowerSeries.X, mul_assoc]
      · simp only [RingHom.comp_apply, r'.fixed a ha, r.fixed a ha, PowerSeries.map_C,
          centre, ArcGates.rescale_C']
  have base (x : Y.B.A) : PowerSeries.map ψ' (r'.line (Y.B.base.ψ x)) =
      PowerSeries.rescale (2 : K) (PowerSeries.map ψ (r.line (Y.B.base.ψ x))) :=
    DFunLike.congr_fun lines (Y.B.base.ψ x)
  rw [hF', hF]
  refine (r.active K ψ).resize_mem (r'.active K ψ') (Units.mk0 (2 : K) (by norm_num))
    ?_ ?_ rfl i v
  · -- The connection also picks up the factor two from the velocity.
    ext j k : 1
    simp only [Ray.active, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      RingHom.comp_apply, Units.val_mk0, base, hc', hc, map_mul, ArcGates.rescale_C', mul_assoc]
  · ext j k : 1
    exact base (Y.g j k)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
