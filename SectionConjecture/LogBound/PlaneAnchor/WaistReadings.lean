import SectionConjecture.LogBound.PlaneAnchor.PinchPieces
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Oriented coordinates on the disjoint union of waist circles

Pull back the winding class from the complex units. Its reading on the
positive circle is one, including at a translated starting angle.
This fixes the signs before restriction from the smoothing.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Module
open scoped unitInterval

private def asUnit : C(Circle, ℂˣ) :=
  ⟨Circle.toUnits, Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩

/-- The positive rotation in the annulus convention. -/
private theorem positive_wind {z : Circle} (u : Path z z)
    (h : ∀ t : I, u t = z * Circle.exp (2 * Real.pi * (t : ℝ))) :
    wind (u.map asUnit.continuous) = 1 := by
  let a := Complex.log z
  let T := 2 * (Real.pi : ℂ) * Complex.I
  have ha : Complex.exp a = z := Complex.exp_log z.coe_ne_zero
  have ht (t : I) : Complex.exp (a + T * (t : ℝ)) = ((u.map asUnit.continuous) t : ℂˣ) := by
    change _ = (u t : ℂ)
    rw [h, Complex.exp_add, ha, Circle.coe_mul, Circle.coe_exp]
    congr 2
    push_cast
    dsimp [T]
    ring
  apply wind_eq
  rw [logDelta_eq _ _ (by fun_prop) ht]
  simp [T]

variable {E A : Type} [TopologicalSpace E] [DiscreteTopology E] [AddCommGroup A]
  {z : E → Circle} (u : ∀ e, Path (z e) (z e))

/-- Every assigned winding extends over the disjoint union. -/
theorem waist_readings (hu : ∀ e (t : I), u e t = z e * Circle.exp (2 * Real.pi * (t : ℝ)))
    (v : E → A) :
    ∃ w : cohom A (E × Circle) 1,
      ∀ e, loopValue ((u e).map (waistIn e).continuous) w = v e := by
  let c := fun i => (pull A asUnit).H 1 (windClass (v i))
  obtain ⟨w, hw⟩ := (bijective_pull_H_of_sigma A (X := fun _ : E => Circle)
    waistIn (split_waists E) 1).2 c
  refine ⟨w, fun e => ?_⟩
  have he : (pull A (waistIn e)).H 1 w = c e := congrFun hw e
  rw [← loopValue_pull, he]
  dsimp only [c]
  rw [loopValue_pull, loopValue_windClass, positive_wind _ (hu e), one_smul]

/-- Rational coordinates in terms of these very loops. -/
def waistReadEquiv [Fintype E]
    (hu : ∀ e (t : I), u e t = z e * Circle.exp (2 * Real.pi * (t : ℝ))) :
    cohom ℚ (E × Circle) 1 ≃ₗ[ℚ] (E → ℚ) := by
  let r : cohom ℚ (E × Circle) 1 →ₗ[ℚ] E → ℚ :=
    LinearMap.pi fun e => (loopValue ((u e).map (waistIn e).continuous)).toRatLinearMap
  have : FiniteDimensional ℚ (cohom ℚ (E × Circle) 1) :=
    Module.Finite.equiv (waistEquiv E).symm
  have hs : Function.Surjective r := by
    intro v
    obtain ⟨w, hw⟩ := waist_readings u hu v
    exact ⟨w, funext hw⟩
  exact LinearEquiv.ofBijective r
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (waistEquiv E).finrank_eq).mpr hs, hs⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
