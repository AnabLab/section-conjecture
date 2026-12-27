import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.LinearCombination

/-!
# Analytic inverse for two fibre coordinates

Keep all parameters fixed and invert the two coordinates simultaneously.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {z : B × ℂ × ℂ}

/-- A nonzero vertical Jacobian makes the derivative injective on fibre directions. -/
theorem fibre_injective {u v : B × ℂ × ℂ → ℂ}
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (hj : fderiv ℂ u z (0, 1, 0) * fderiv ℂ v z (0, 0, 1) -
      fderiv ℂ u z (0, 0, 1) * fderiv ℂ v z (0, 1, 0) ≠ 0) :
    Function.Injective (fun a : ℂ × ℂ => fderiv ℂ (fun t => (u t, v t)) z (0, a)) := by
  have vertical (L : B × ℂ × ℂ →L[ℂ] ℂ) (a b : ℂ) :
      L (0, a, b) = a * L (0, 1, 0) + b * L (0, 0, 1) := by
    have h : ((0, a, b) : B × ℂ × ℂ) =
        a • ((0, 1, 0) : B × ℂ × ℂ) + b • ((0, 0, 1) : B × ℂ × ℂ) := by
      simp [Prod.smul_mk]
    rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  rw [(hu.differentiableAt.hasFDerivAt.prodMk hv.differentiableAt.hasFDerivAt).fderiv] at h
  change (fderiv ℂ u z (0, a, b), fderiv ℂ v z (0, a, b)) =
    (fderiv ℂ u z (0, c, d), fderiv ℂ v z (0, c, d)) at h
  simp only [vertical _ a b, vertical _ c d] at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  apply Prod.ext
  · apply mul_left_cancel₀ hj
    linear_combination fderiv ℂ v z (0, 0, 1) * h₁ - fderiv ℂ u z (0, 0, 1) * h₂
  · apply mul_left_cancel₀ hj
    linear_combination fderiv ℂ u z (0, 1, 0) * h₂ - fderiv ℂ v z (0, 1, 0) * h₁

/-- A local analytic inverse in the fibre variables, analytic also in the parameters. -/
theorem fibre_inverse [FiniteDimensional ℂ B] {F : B × ℂ × ℂ → ℂ × ℂ}
    (hf : AnalyticAt ℂ F z)
    (hi : Function.Injective (fun a : ℂ × ℂ => fderiv ℂ F z (0, a))) :
    ∃ g : B × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ g (z.1, F z) ∧
      (∀ᶠ u in 𝓝 z, g (u.1, F u) = u.2) ∧
      ∀ᶠ v in 𝓝 (z.1, F z), F (v.1, g v) = v.2 := by
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  let T (u : B × ℂ × ℂ) := (u.1, F u)
  have ht : AnalyticAt ℂ T z := analyticAt_fst.prod hf
  have inj : Function.Injective (fderiv ℂ T z) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, a⟩ h
    rw [show fderiv ℂ T z = _ from
      (hasFDerivAt_fst.prodMk hf.differentiableAt.hasFDerivAt).fderiv] at h
    change (s, fderiv ℂ F z (s, a)) = (0, 0) at h
    obtain ⟨rfl, ha⟩ := Prod.mk.inj h
    exact Prod.ext rfl (hi (ha.trans (map_zero (fderiv ℂ F z)).symm))
  have surj : Function.Surjective (fderiv ℂ T z) :=
    (fderiv ℂ T z).toLinearMap.injective_iff_surjective.mp inj
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ T z)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  have hs : HasStrictFDerivAt T e.toContinuousLinearMap z := ht.hasStrictFDerivAt
  let G := hs.localInverse
  have hg : AnalyticAt ℂ G (T z) :=
    (ht.contDiffAt.to_localInverse hs.hasFDerivAt (by simp)).analyticAt
  refine ⟨fun v => (G v).2, analyticAt_snd.comp hg, ?_, ?_⟩
  · filter_upwards [hs.eventually_left_inverse] with u hu
    exact congrArg Prod.snd hu
  · filter_upwards [hs.eventually_right_inverse] with v hv
    have h₁ := congrArg Prod.fst hv
    change (G v).1 = v.1 at h₁
    rw [← h₁]
    exact congrArg Prod.snd hv

end SectionConjecture.LogBound.PlaneAnchor.Node
