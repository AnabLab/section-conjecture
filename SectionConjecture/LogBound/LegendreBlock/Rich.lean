import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SymMonodromy
import SectionConjecture.LogBound.LegendreBlock.Variation
import SectionConjecture.LogBound.LegendreBlock.Loops

/-!
# The two rank-two monodromies on a common fibre

Use the degree-one case of the binary symmetric power calculation
on the original integral basis. Then lift loops in the product to
the common punctured line.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Modularity.Pat Matrix

variable {H S T : Hall}

/-- The divided monomials of degree one have the original order. -/
theorem degree_one (A : Matrix (Fin 2) (Fin 2) ℚ) : DP.mat 1 A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [DP.mat, DP.pure, Polynomial.coeff_add, Polynomial.coeff_C_mul]

/-- Monodromy spans all endomorphisms of the original rank-two system. -/
theorem rich {V : ArithmeticSystem 2 T (Fin 2)} (h : HasTransverseShifts V) : Rich V := by
  have span := h.rich 1
  unfold Rich at span ⊢
  refine top_unique (span.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, t, e, rfl⟩
  refine ⟨s, t, e, ?_⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M.map (algebraMap ℚ ℂ))
    (degree_one (V.shift s t e).val).symm

/-- The geometric independence condition implies the full span on
each fibre, for the actual Hom coefficient. -/
theorem hom_vertical {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {L : Coeff (LegendreFamily.line E).H (Fin 2)}
    {b : Hom S H} {f₁ f₂ : Pass S (LegendreFamily.line E).H}
    (h : HasTransverseShifts L.toArithmeticSystem) (indep : Independent b f₁ f₂) :
    FullVerticalSpan b (hom L f₁ f₂).toArithmeticSystem :=
  vertical indep (rich h)

end SectionConjecture.LogBound.LegendreBlock
