import SectionConjecture.Curves.Hurwitz

/-!
# Subfields of curve function fields over an algebraically closed field

For draft Lemma 7.1 (`lem:separate`, layerfinite.tex l.31–37): the function field of the common
image curve lies in the function fields of both curves, and Riemann–Hurwitz makes these
inclusions equalities. Let `k` be algebraically closed and `M ⊆ M'` intermediate fields of `L/k`.

* `IntermediateField.isCurveFunctionField_of_le`: if `M'` is a curve function field and `M ≠ k`
  is finitely generated, then `M` is a curve function field.
* `IntermediateField.finiteDimensional_of_le`: if both are curve function fields, `M'` is finite
  over `M`.
* `IntermediateField.eq_of_le_of_genus_le`: if moreover `2 ≤ g(M') ≤ g(M)`, then `M = M'`
  (`finrank_eq_one_of_genus_le`).
-/

namespace SectionConjecture.IntermediateField

open Module

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- A nonconstant finitely generated subfield `M` of a curve function field `M'` over an
algebraically closed field `k` is a curve function field. Its transcendence degree is positive,
as `k` is algebraically closed and `M ≠ k`, and at most that of `M'`. -/
theorem isCurveFunctionField_of_le [IsAlgClosed k] {M M' : IntermediateField k L} (hle : M ≤ M')
    (hM' : IsCurveFunctionField k M') (hfg : M.FG) (hM : M ≠ ⊥) : IsCurveFunctionField k M where
  fg := IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hfg)
  trdeg_eq_one := by
    have hle1 : Algebra.trdeg k M ≤ 1 := hM'.trdeg_eq_one ▸
      trdeg_le_of_injective (IntermediateField.inclusion hle)
        (IntermediateField.inclusion_injective hle)
    have hne : Algebra.trdeg k M ≠ 0 := fun h0 ↦ by
      have : Algebra.IsAlgebraic k M := trdeg_eq_zero_iff.mp h0
      exact hM (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic M)
    exact (Cardinal.le_one_iff.mp hle1).resolve_left hne
  algClosed x hx := by
    have := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    have h :=
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {x})
    have hx' : x ∈ (⊥ : IntermediateField k M) :=
      h ▸ IntermediateField.mem_adjoin_simple_self k x
    exact IntermediateField.mem_bot.mp hx'

/-- If `M ⊆ M'` are curve function fields over `k`, then `M'` is finite over `M`: it is
algebraic over `M`, the transcendence degrees being equal, and finitely generated. -/
theorem finiteDimensional_of_le {M M' : IntermediateField k L} (hle : M ≤ M')
    (hM : IsCurveFunctionField k M) (hM' : IsCurveFunctionField k M') :
    letI : Algebra M M' := (IntermediateField.inclusion hle).toAlgebra
    FiniteDimensional M M' := by
  let : Algebra M M' := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k M M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul M M' :=
    (faithfulSMul_iff_algebraMap_injective M M').mpr (IntermediateField.inclusion_injective hle)
  have htr := trdeg_add_eq k M (A := M')
  rw [hM.trdeg_eq_one, hM'.trdeg_eq_one] at htr
  have h0 : Algebra.trdeg M M' = 0 := by
    by_contra ht
    have h1 : (1 : Cardinal) ≤ Algebra.trdeg M M' := Cardinal.one_le_iff_ne_zero.mpr ht
    have h2 : (1 : Cardinal) + 1 ≤ 1 := by
      calc (1 : Cardinal) + 1 ≤ 1 + Algebra.trdeg M M' := by gcongr
        _ = 1 := htr
    exact absurd h2 (by norm_num)
  have : Algebra.IsAlgebraic M M' := trdeg_eq_zero_iff.mp h0
  obtain ⟨s, hs⟩ := hM'.fg
  have hle' : IntermediateField.adjoin k (s : Set M') ≤
      (IntermediateField.adjoin M (s : Set M')).restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
  have htop : IntermediateField.adjoin M (s : Set M') = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hle' (hs ▸ trivial : x ∈ IntermediateField.adjoin k (s : Set M'))
  have : FiniteDimensional M (IntermediateField.adjoin M (s : Set M')) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- **Riemann–Hurwitz for subfields** (the last step of draft Lemma 7.1, `lem:separate`,
layerfinite.tex l.35–37). If `M ⊆ M'` are curve function fields over an algebraically closed
field `k` of characteristic zero with `2 ≤ g(M') ≤ g(M)`, then `M = M'`. -/
theorem eq_of_le_of_genus_le [CharZero k] [IsAlgClosed k] {M M' : IntermediateField k L}
    (hle : M ≤ M') (hM : IsCurveFunctionField k M) (hM' : IsCurveFunctionField k M')
    (hg : 2 ≤ genus k M') (hgle : genus k M' ≤ genus k M) : M = M' := by
  let : Algebra M M' := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k M M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional M M' := finiteDimensional_of_le hle hM hM'
  have h1 : finrank M M' = 1 := finrank_eq_one_of_genus_le hM hM' hg hgle
  have hbot : (⊤ : IntermediateField M M') = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp (by rw [IntermediateField.finrank_top']; exact h1)
  refine le_antisymm hle fun x hx ↦ ?_
  have hx' : (⟨x, hx⟩ : M') ∈ (⊥ : IntermediateField M M') := hbot ▸ IntermediateField.mem_top
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx'
  have hyx : (algebraMap M M' y : L) = x := congrArg Subtype.val hy
  rw [← hyx]
  exact y.2

end SectionConjecture.IntermediateField
