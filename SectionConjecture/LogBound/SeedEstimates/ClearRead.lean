import SectionConjecture.LogBound.JointPlan.Centres.StrictRead
import SectionConjecture.LogBound.SeedEstimates.CentralRead
import Mathlib.RingTheory.Localization.Integer

/-!
# Simultaneous clearing of the central equations and output

For #2721 and trmark 7–31, choose one denominator before the levels.
The starting integral coordinates may already mix the ordered inputs.
The output denominator need not be odd.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.RationalRead

variable {W I J : Type} [Fintype W] [Finite I] [Finite J]

/-- Include every integral coordinate in the rational space. -/
def includeZ (I : Type) : (I → ℤ) →ₗ[ℤ] (I → ℚ) :=
  LinearMap.pi fun i => (algebraMap ℤ ℚ).toIntLinearMap.comp (LinearMap.proj i)

theorem injective (I : Type) : Function.Injective (includeZ I) := by
  intro x y h
  funext i
  exact Int.cast_injective (α := ℚ) (congrFun h i)

private theorem clear (f : (J → ℤ) →ₗ[ℤ] (I → ℚ)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g : (J → ℤ) →ₗ[ℤ] (I → ℤ),
      ∀ x, includeZ I (g x) = d • f x := by
  classical
  let := Fintype.ofFinite J
  let B := Pi.basisFun ℤ J
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : J × I => f (B p.1) p.2)
  choose z hz using fun j i =>
    (show ∃ a : ℤ, algebraMap ℤ ℚ a = (d : ℤ) • f (B j) i from hd (j, i))
  let g := B.constr ℤ z
  have eq : (includeZ I).comp g = (d : ℤ) • f := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply, show g (B j) = z j from B.constr_basis ℤ z j]
    exact funext (hz j)
  exact ⟨d, nonZeroDivisors.ne_zero d.property, g, fun x => LinearMap.congr_fun eq x⟩

/-- The same integer clears every equation and every output in these coordinates. -/
structure Cleared (a : RationalRead W I) (b : (J → ℤ) →ₗ[ℤ] (W → ℚ)) where
  d : ℤ
  ne : d ≠ 0
  equations : (J → ℤ) →ₗ[ℤ] (a.rows → ℤ)
  columns : (J → ℤ) →ₗ[ℤ] (I → ℤ)
  test : ∀ x, includeZ _ (equations x) = d • a.test.mulVecLin (b x)
  out : ∀ x, includeZ _ (columns x) = d • a.out.mulVecLin (b x)

/-- Clear together, so this choice does not depend on a flag step, a
marking at the endpoint, or a later power of two. -/
theorem exists_cleared (a : RationalRead W I) (b : (J → ℤ) →ₗ[ℤ] (W → ℚ)) :
    Nonempty (a.Cleared b) := by
  let F := (a.test.mulVecLin.restrictScalars ℤ).comp b
  let G := (a.out.mulVecLin.restrictScalars ℤ).comp b
  let h : (J → ℤ) →ₗ[ℤ] (a.rows ⊕ I → ℚ) := LinearMap.pi fun i =>
    Sum.elim (fun r => (LinearMap.proj r).comp F) (fun r => (LinearMap.proj r).comp G) i
  obtain ⟨d, hd, g, eg⟩ := clear h
  refine ⟨d, hd, (LinearMap.funLeft ℤ ℤ Sum.inl).comp g,
    (LinearMap.funLeft ℤ ℤ Sum.inr).comp g, fun x => ?_, fun x => ?_⟩
  · exact funext fun i => congrFun (eg x) (.inl i)
  · exact funext fun i => congrFun (eg x) (.inr i)

namespace Cleared

open JointPlan.Centres.ClearedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {a : RationalRead W I} {b : (J → ℤ) →ₗ[ℤ] (W → ℚ)} (c : a.Cleared b)

omit [Finite I] [Finite J] in
theorem allowed (x : J → ℤ) : x ∈ c.equations.ker ↔ b x ∈ a.space := by
  change c.equations x = 0 ↔ a.test.mulVecLin (b x) = 0
  rw [← (injective _).eq_iff, map_zero, c.test, smul_eq_zero_iff_right c.ne]

omit [Finite I] [Finite J] in
/-- On the integral restriction the columns read the rational image
multiplied by exactly the previously fixed denominator. -/
theorem agrees (x : c.equations.ker) :
    ((c.d : ℚ) • a.value) ⟨b x, (c.allowed x).mp x.property⟩ =
      includeZ I (c.columns x) := by
  rw [c.out, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  rfl

omit [Finite I] [Finite J] in
/-- At every threshold the integral weight step is exactly the saturation
of the filtered image. This is the strictness input to model_bounds. -/
theorem strict {U : ModuleFlag ℚ W} {V : ModuleFlag ℚ I}
    (full : Submodule.span ℚ (Set.range b) = ⊤) (h : a.Carries U V) (j : ℝ → ℤ) :
    ∀ t, ((V (j t)).restrictScalars ℤ).comap (includeZ I) =
      rationalCut (includeZ I)
        (((((U (j t)).restrictScalars ℤ).comap b).comap c.equations.ker.subtype).map
          (c.columns.comp c.equations.ker.subtype)) := by
  apply strict_of_rational c.equations (c.columns.comp c.equations.ker.subtype) b full
    (includeZ I) a.space c.allowed ((c.d : ℚ) • a.value) c.agrees
    (fun t => U (j t)) (fun t => V (j t))
  intro t
  have hn : (c.d : ℚ) ≠ 0 := by exact_mod_cast c.ne
  rw [Submodule.map_smul _ _ _ hn, h.strict]

end Cleared
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.RationalRead
