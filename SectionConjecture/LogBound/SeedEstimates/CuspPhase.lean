import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay
import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch
import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# Splitting the phase on the prescribed root cover

For the moving page in trcal, use radians on the logarithm cover of the
cusp parameter. The sector and turn together recover the prescribed
root itself. Taking only the sector would retain only its power.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open scoped Real

variable (ℓ : PrescribedBranch ℂ)

/-- Radians on the logarithm cover, with the given cusp depth. -/
def cuspLog (α : ℝ) : ℂ := logRay (ℓ.S false) + (α / (2 * π) : ℝ)

def turn (α : ℝ) : ℤ := ⌊(cuspLog ℓ α).re⌋

def phase (α : ℝ) : ℂ := cuspLog ℓ α - turn ℓ α

theorem phase_turn (α : ℝ) : phase ℓ α + turn ℓ α = cuspLog ℓ α :=
  sub_add_cancel _ _

theorem phase_bounds (α : ℝ) :
    ‖MarkedSystems.Puiseux.q (phase ℓ α)‖ = Real.exp (-ℓ.S false) ∧
      |(phase ℓ α).re| ≤ 1 := by
  constructor
  · have h := norm_q_logRay (ℓ.S false)
    rw [MarkedSystems.Puiseux.norm_q] at h ⊢
    simpa only [phase, cuspLog, Complex.sub_im, Complex.intCast_im, sub_zero,
      Complex.add_im, Complex.ofReal_im, add_zero] using h
  · rw [phase, Complex.sub_re, Complex.intCast_re, turn, ← Int.fract]
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

/-- A representative of the input angle retaining the actual root. -/
def rootAngle (θ : Spin) : ℝ := (ℓ.d : ℕ) * Complex.arg (θ false)

theorem phase_root (θ : Spin) :
    MarkedSystems.Puiseux.q
      ((phase ℓ (rootAngle ℓ θ) + turn ℓ (rootAngle ℓ θ)) / (ℓ.d : ℕ)) =
        VolumeComparison.Puiseux.tint ℓ.e ℓ.S θ false := by
  rw [phase_turn, MarkedSystems.Puiseux.q]
  have hd : ((ℓ.d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ℓ.d.pos.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2 * π * Complex.I * (cuspLog ℓ (rootAngle ℓ θ) / (ℓ.d : ℕ)) =
      ((-(ℓ.S false / (ℓ.d : ℕ)) : ℝ) : ℂ) + Complex.arg (θ false) * Complex.I := by
    rw [cuspLog, rootAngle, logRay_def]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [he, Complex.exp_add, ← Complex.ofReal_exp]
  congr 1
  simpa using Complex.norm_mul_exp_arg_mul_I (θ false)

end SectionConjecture.LogBound.SeedEstimates.M5
