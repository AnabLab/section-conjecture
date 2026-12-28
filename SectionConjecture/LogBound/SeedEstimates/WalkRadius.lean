import SectionConjecture.LogBound.SeedEstimates.WalkIdent
import SectionConjecture.LogBound.SeedEstimates.LandingActive
import SectionConjecture.LogBound.SeedEstimates.PhaseSample

/-!
# The ordinary reading at every spin of the sampled displacement

The disc available on the desk has a fixed positive radius. A sampled
phase lies in it and is nonzero, so the ordinary comparison applies.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport Period PadCalculus OrdinaryTree
open HodgeBounds HodgeBounds.FourierGates
open scoped LaurentSeries

variable {P : Type} {n : FI} (B : P → ℂ → ModuleFlag ℂ n)

theorem WalkAt.on_window (D : P → ℂ → Σ m : FI, ModuleFlag ℂ m)
    {U : Set P} {r : ℝ} (hr : 0 < r)
    (same : ∀ p ∈ U, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → D p z = ⟨n, B p z⟩) :
    ∀ᵂ M, ∀ [IndexWorld M] {k : ★ℝ} [Giant k] {p p' : ★P} {z : ★ℂ}, p = p' →
      ☆(p ∈ U) → z ≠ 0 → InSmallDisc (Poly k) z →
      ☆(D p z = (⟨n, B p' z⟩ : Σ m : FI, ModuleFlag ℂ m)) := by
  eventually M =>
  intro _ k _ p p' z eq hp nz wet
  subst p'
  have low : BoundLE Limited (Poly k) := BoundLE.subpower.trans BoundLE.poly
  have h := wet (show (0 : ★ℝ) ≤ ☆(r⁻¹) by transfer; exact (inv_pos.2 hr).le)
    (low (by transfer; exact (inv_pos.2 hr).le) (‡(limited_fixed r⁻¹)))
  rw [abv_cnorm] at h
  unfold cnorm at h
  transfer +merge [hp, nz, h]
  rw [mul_inv_lt_iff₀ hr, one_mul] at h
  exact same p hp z nz h

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
