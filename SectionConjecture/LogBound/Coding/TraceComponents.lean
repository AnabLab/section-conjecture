import SectionConjecture.LogBound.Coding.FixedPair

/-!
# Size and denominator of the integral-basis components

Trperiod 917–920, pocode 121–162 and Proof-Bands §3. Resolve each
coefficient in the integral basis of the fixed field. The moving
denominator clears every component. At infinity the trace-dual basis
gives a fixed comparison with the sum over the complex embeddings.
-/

namespace SectionConjecture.LogBound.Coding.Components

noncomputable section

open Module NumberField
open scoped NumberField

variable (F : Type) [Field F] [NumberField F]

abbrev Index := Free.ChooseBasisIndex ℤ (𝓞 F)

variable {F}

/-- The i-th rational component in the integral basis. -/
def part (x : F) (i : Index F) : ℚ := (integralBasis F).repr x i

/-- A single common denominator for the algebraic coefficients is
a denominator for every rational component, with no discriminant. -/
theorem integral {x : F} {D : ℕ} (h : IsIntegral ℤ (D * x)) (i : Index F) :
    ∃ m : ℤ, (m : ℚ) = D * part x i := by
  let y : 𝓞 F := ⟨D * x, h⟩
  refine ⟨(RingOfIntegers.basis F).repr y i, ?_⟩
  have h1 := integralBasis_repr_apply F y i
  change (integralBasis F).repr (D * x) i = _ at h1
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at h1
  exact h1.symm

theorem recover (x : F) : ∑ i, part x i • integralBasis F i = x :=
  (integralBasis F).sum_repr x

theorem trace (x : F) (i : Index F) :
    part x i = Algebra.trace ℚ F (x * (integralBasis F).traceDual i) := by
  simpa only [part, Basis.traceDual_traceDual, Algebra.traceForm_apply] using
    (integralBasis F).traceDual.traceDual_repr_apply x i

/-- A constant depending only on the fixed field and its chosen basis. -/
def weight (i : Index F) : ℝ :=
  ∑ σ : F →ₐ[ℚ] ℂ, ‖σ ((integralBasis F).traceDual i)‖

theorem weight_nonneg (i : Index F) : 0 ≤ weight i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_part (x : F) (i : Index F) :
    ‖part x i‖ ≤ weight i * ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := by
  have he : ‖part x i‖ = ‖algebraMap ℚ ℂ (part x i)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
  rw [he, trace, trace_eq_sum_embeddings ℂ, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun σ hσ => ?_)
  rw [map_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun τ : F →ₐ[ℚ] ℂ =>
      ‖τ ((integralBasis F).traceDual i)‖) (fun _ _ => norm_nonneg _) hσ) (norm_nonneg _)

end
end SectionConjecture.LogBound.Coding.Components
