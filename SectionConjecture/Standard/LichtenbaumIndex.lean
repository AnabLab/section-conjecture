import SectionConjecture.Curves.DivisorClasses
import SectionConjecture.Standard.CurvePeriod
import SectionConjecture.Curves.Hurwitz

/-!
# Lichtenbaum's relation between the period, index and genus

The canonical divisor supplies the second divisibility in Stix, Theorem 10(2),
once the relation between the three invariants is known.
-/

namespace SectionConjecture.Standard

/-- The nonnegative generator of the subgroup of divisor degrees is the index of the curve. -/
def IsCurveIndex (k F : Type) [Field k] [Field F] [Algebra k F] (i : ℕ) : Prop :=
  (∃ A : Divisor k F, A.deg = (i : ℤ)) ∧ ∀ A : Divisor k F, (i : ℤ) ∣ A.deg

/-- The image of the degree map is a subgroup of the integers, hence cyclic. -/
theorem exists_curveIndex (k F : Type) [Field k] [Field F] [Algebra k F] :
    ∃ i : ℕ, IsCurveIndex k F i := by
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic (Divisor.degHom k F).range
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs a] at ha
  refine ⟨a.natAbs, ?_, fun A => ?_⟩
  · change (a.natAbs : ℤ) ∈ (Divisor.degHom k F).range
    rw [ha, Int.mem_zmultiples_iff]
  · rw [← Int.mem_zmultiples_iff, ← ha]
    exact ⟨A, rfl⟩

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- **Standard result.** S. Lichtenbaum, *Duality theorems for curves over p-adic fields*,
Invent. Math. 7 (1969), Theorem 7, as stated in J. Stix, arXiv:0802.4125, Theorem 10.
For a smooth projective curve over a finite extension of `ℚ_p`, the index divides
`period + 1 - genus`.

Searched Mathlib, openai/math, TauCeti, Stacks and the other pinned libraries for
Lichtenbaum duality for curves and the period-index relation. No such result was found.
This needs further decomposition. -/
theorem index_dvd_period_add_one_sub_genus (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F) {i P : ℕ}
    (hi : IsCurveIndex k F i) (hP : IsCurvePeriod hF P) :
    (i : ℤ) ∣ (P : ℤ) + 1 - genus k F := by
  sorry

/-- Twice the period is the sum of twice `period + 1 - genus` and the degree
of the canonical divisor. See Stix, Theorem 10(2). -/
theorem IsCurveIndex.dvd_two_mul_of_dvd_add_one_sub_genus (hF : IsCurveFunctionField k F)
    {i P : ℕ} (hi : IsCurveIndex k F i) (h : (i : ℤ) ∣ (P : ℤ) + 1 - genus k F) :
    i ∣ 2 * P := by
  have := hF.isFunctionField
  obtain ⟨A, hA⟩ := Divisor.toWC_surjective (WeilCurves.FunctionField.canonical k F)
  have hc := hi.2 A
  rw [← Divisor.deg_toWC, hA, WeilCurves.FunctionField.deg_canonical, ← genus_eq hF] at hc
  have hd : (i : ℤ) ∣ 2 * (P : ℤ) := by
    convert dvd_add (dvd_mul_of_dvd_right h (2 : ℤ)) hc using 1
    ring
  exact_mod_cast hd

end SectionConjecture.Standard
