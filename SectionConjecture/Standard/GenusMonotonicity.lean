import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Standard.FiniteCurveField
import SectionConjecture.Standard.InseparableGenus

/-!
# Genus in finite extensions over algebraically closed constants

The separable part is Riemann–Hurwitz. The purely inseparable part is
a Frobenius twist, including when the residue characteristic divides
the degree of the extension.
-/

namespace SectionConjecture.Standard

open Module IntermediateField

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [IsAlgClosed k]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]

/-- The Hurwitz bound in the separable case in arbitrary characteristic. -/
private theorem genus_le_of_separable [Algebra.IsSeparable F E]
    (hF : IsCurveFunctionField k F) : genus k F ≤ genus k E := by
  have hE : IsCurveFunctionField k E := curve_of_finite_extension_of_isAlgClosed hF
  have := hF.isFunctionField
  have := hE.isFunctionField
  have hd := WeilCurves.FunctionField.Divisor.deg_nonneg
    (WeilCurves.FunctionField.different_nonneg (k := k) (K := F) (L := E))
  have h := WeilCurves.FunctionField.riemannHurwitz (k := k) (K := F) (L := E)
  rw [← genus_eq hF, ← genus_eq hE] at h
  rcases Nat.eq_zero_or_pos (genus k F) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  have hn : (1 : ℤ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
  have hg : (1 : ℤ) ≤ genus k F := by exact_mod_cast hpos
  have : (genus k F : ℤ) ≤ genus k E := by nlinarith
  exact_mod_cast this

/-- The genus of a one-variable function field over an algebraically closed
field cannot decrease in a finite extension. See Stichtenoth, *Algebraic
Function Fields and Codes*, Corollary 3.5.7 and §3.10. -/
theorem genus_le_of_finite (hF : TauCeti.IsFunctionField k F) : genus k F ≤ genus k E := by
  have hc : IsCurveFunctionField k F := by
    refine ⟨fg_top_iff.mpr hF.essFiniteType, hF.trdeg_eq_one, fun x hx ↦ ?_⟩
    have := isAlgebraic_adjoin_simple hx.isIntegral
    have h := eq_bot_of_isAlgClosed_of_isAlgebraic k⟮x⟯
    exact mem_bot.mp (h ▸ mem_adjoin_simple_self k x)
  let S := separableClosure F E
  have : IsScalarTower k S E := .of_algebraMap_eq fun _ ↦ rfl
  have hS : TauCeti.IsFunctionField k S := hF.finite_extension
  refine (genus_le_of_separable (E := S) hc).trans_eq ?_
  rw [genus_eq_tauCeti, genus_eq_tauCeti]
  exact (genus_eq_of_isPurelyInseparable hS).symm

end SectionConjecture.Standard
