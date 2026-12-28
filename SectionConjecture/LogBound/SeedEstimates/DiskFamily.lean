import SectionConjecture.LogBound.SeedEstimates.CuspWindow
import Mathlib.Topology.Homotopy.Lifting

/-!
# Horizontal evaluations on a family of ordered disks

Trmark 155–174, 187–220. The centres and the displacement
vary together. Lifts are only chosen pointwise on the disks.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial

variable {J : Hall} {R : Type} [CommRing R] [Algebra R[X] J.A] [Algebra.Etale R[X] J.A]
    {ev : J.A →+* R} {C : Cage J} {L : Type} {b : L → J.A}
    {K : Set (L → ℂ)} {δ : ℝ} {Y : Type} [TopologicalSpace Y]
    {χ : Y → R →+* ℂ} (D : ∀ y, DiskLift ev C b (χ y) K δ)

/-- Evaluate at a moving argument in the common disk.
The individual lifts need no continuity hypothesis in the parameter. -/
theorem DiskLift.continuous_family (hc : ∀ r, Continuous fun y => χ y r)
    (s : Y → ℂ) (hs : Continuous s) (mem : ∀ y, ‖s y‖ ≤ δ) :
    Continuous fun y => (D y).a (s y) := by
  have small (p : unitInterval × Y) : ‖((p.1 : ℝ) : ℂ) * s p.2‖ ≤ δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans (mem p.2)
  let q (p : unitInterval × Y) : Sol (algebraMap ℤ ℂ) J.A :=
    ⟨(D p.2).along (s p.2) p.1, fun _ => by simp⟩
  have hloc : IsLocalHomeomorph (Sol.restrict R[X] (ι := algebraMap ℤ ℂ) (B := J.A)) :=
    Analytic.HolIsoAt.isLocalHomeomorph (Sol.holIsoAt_restrict R[X])
  have heval (P : R[X]) :
      Continuous fun p : unitInterval × Y => eval₂ (χ p.2) (((p.1 : ℝ) : ℂ) * s p.2) P := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [eval₂_add]
      exact hP.add hQ
    | monomial n r =>
      simp only [eval₂_monomial]
      have := hc r
      fun_prop
  have hbase : Continuous (Sol.restrict R[X] ∘ q) := (Sol.continuous_iff _).mpr fun P =>
    (heval P).congr fun p => ((D p.2).coord _ (small p) P).symm
  have hq : Continuous q := hloc.continuous_lift (T2Space.isSeparatedMap _) ⟨_, hbase⟩ rfl
    ((Sol.continuous_iff _).mpr fun r => (hc (ev r)).congr fun y =>
      (RingHom.congr_fun ((D y).along_zero (s y)) r).symm)
    (fun y => (Sol.continuous_iff _).mpr
      (continuous_points.mp ((D y).along_continuous (mem y))))
  refine continuous_points.mpr fun r => ?_
  refine (((Sol.continuous_apply r).comp hq).comp (Continuous.prodMk_right 1)).congr fun y => ?_
  simp [q, DiskLift.along]

end SectionConjecture.LogBound.SeedEstimates.CuspLine
