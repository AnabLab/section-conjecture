import SectionConjecture.LogBound.Analytic.SeriesEtale
import SectionConjecture.LogBound.Analytic.SeriesRadii
import SectionConjecture.LogBound.Analytic.SeriesRing
import SectionConjecture.LogBound.Analytic.SeriesRoot
import SectionConjecture.LogBound.MarkedCharts.RoomAbsolute
import SectionConjecture.LogBound.MarkedCharts.RoomLiftConvergence
import SectionConjecture.LogBound.MarkedCharts.RoomTaylor

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Convergence

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux

namespace RoomPolydisk

/-- The convergent power series over `ℂ` form a subring. -/
def convergentSubring (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {f | Analytic.IsConvergent f}
  mul_mem' ha hb := Analytic.IsConvergent.mul ha hb
  one_mem' := by simpa using Analytic.isConvergent_C (σ := σ) 1
  add_mem' ha hb := Analytic.IsConvergent.add ha hb
  zero_mem' := by simpa using Analytic.isConvergent_C (σ := σ) 0
  neg_mem' {f} hf := by
    simpa using Analytic.IsConvergent.mul (Analytic.isConvergent_C (σ := σ) (-1)) hf

/-- Convergence in finitely many variables passes from the base of an étale algebra to
the whole algebra. -/
theorem isConvergent_of_etale {σ : Type} [Finite σ] {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.Etale R B] (φ : B →+* MvPowerSeries σ ℂ)
    (hR : ∀ a : R, Analytic.IsConvergent (φ (algebraMap R B a))) (b : B) :
    Analytic.IsConvergent (φ b) :=
  Analytic.mem_of_etale (convergentSubring σ)
    (fun _ hF _ hy hu => Analytic.IsConvergent.of_simpleRoot hF hy
      (hu.map MvPowerSeries.constantCoeff).ne_zero) φ hR b

end RoomPolydisk

variable {S : Bottom} {M : MarkedChart S} {U : Coords S}

/-- One polydisk gives absolute convergence for the lift, with room for an outer
corner, and for the mixed markings off the root divisor. -/
theorem room_polydisk (L : M.RoomLift U) (σ₀ : qbar →+* ℂ) :
    ∃ r > 0, ∀ w : U.Var → ℂ, (∀ i, ‖w i‖ < r) →
      (∀ x, ∃ b : U.Var → ℂ, Absolute σ₀ b ((sew U.Var qbar).comp L.δ x) ∧
        ∀ i, ‖w i‖ < ‖b i‖) ∧
      (∀ x, Absolute σ₀ w ((sew U.Var qbar).comp L.δ x)) ∧
      (w none ≠ 0 → ∀ f, Absolute σ₀ w (L.marking f)) := by
  have hTaylor (a : S.A) := convergent_taylor (U := U) M.q σ₀ Analytic.isConvergent_C
    Analytic.isConvergent_X (fun hf hg => Analytic.IsConvergent.add hf hg)
    (fun hf hg => Analytic.IsConvergent.mul hf hg)
    (fun φ hR b => RoomPolydisk.isConvergent_of_etale φ hR b) a
  exact absolute_roomLift L σ₀ (fun x => convergent_roomLift L σ₀ hTaylor
      (Analytic.isConvergent_X none) (fun hf hg => Analytic.IsConvergent.add hf hg)
      (fun hf hg => Analytic.IsConvergent.mul hf hg)
      (fun φ hR b => RoomPolydisk.isConvergent_of_etale φ hR b) x)
    (fun hf => Analytic.IsConvergent.summable hf)

end SectionConjecture.LogBound.MarkedCharts.Convergence
