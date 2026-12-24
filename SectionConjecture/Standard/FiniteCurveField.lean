import SectionConjecture.Curves.Places

/-!
# Finite extensions over algebraically closed constants
-/

namespace SectionConjecture.Standard

open scoped IntermediateField

/-- A finite extension of a curve function field over an algebraically closed field
is again a curve function field over the same constants. -/
theorem curve_of_finite_extension_of_isAlgClosed {k E L : Type}
    [Field k] [IsAlgClosed k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [FiniteDimensional E L] (hE : IsCurveFunctionField k E) :
    IsCurveFunctionField k L := by
  refine ⟨?_, ?_, ?_⟩
  · have : Algebra.EssFiniteType k E := IntermediateField.fg_top_iff.mp hE.fg
    exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp k E L)
  · have h := trdeg_add_eq k E (A := L)
    rw [hE.trdeg_eq_one, trdeg_eq_zero (R := E) (A := L), add_zero] at h
    exact h.symm
  · intro x hx
    have := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮x⟯
    exact IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_adjoin_simple_self k x)

end SectionConjecture.Standard
