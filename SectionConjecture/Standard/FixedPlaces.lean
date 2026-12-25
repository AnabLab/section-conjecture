import SectionConjecture.Ported.WeilCurves.FunctionField.ZerosPoles
import SectionConjecture.Ported.WeilCurves.FunctionField.Residue

/-!
# Fixed places of an automorphism of a function field

Let `L / k` be a function field of one variable over an algebraically closed field `k`. A
`k`-automorphism `α ≠ 1` of `L` fixes only finitely many places of `L / k`: a nonidentity
automorphism of a curve has only finitely many fixed points. Draft Lemma 8.2 (`lem:graph`,
cutjoint.tex l.131–133) uses this to show that the marks determine an automorphism.
-/

namespace SectionConjecture.Standard

variable {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
  [WeilCurves.FunctionField.IsFunctionField k L]

/-- Over an algebraically closed field `k`, every element of a place `P` of `L / k` is congruent
to a constant modulo the maximal ideal: the residue field of `P` is finite over `k`, so it is
`k`. -/
theorem exists_sub_algebraMap_mem_nonunits (P : WeilCurves.FunctionField.Place k L) {x : L}
    (hx : x ∈ P.1) : ∃ c : k, x - algebraMap k L c ∈ P.1.nonunits := by
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := P.ResidueField)).2 (P.residue ⟨x, hx⟩)
  have h : P.residue (⟨x, hx⟩ - P.baseHom c) = 0 := by
    rw [map_sub, ← hc, WeilCurves.FunctionField.Place.algebraMap_residueField, sub_self]
  exact ⟨c, ValuationSubring.coe_mem_nonunits_iff.mpr ((P.residue_eq_zero_iff).mp h)⟩

/-- **Standard result.** A nonidentity automorphism `α` of a function field of one variable
`L / k` over an algebraically closed field `k` fixes only finitely many places: a nonidentity
automorphism of a curve has only finitely many fixed points.

Proof: choose `t` with `α t ≠ t`. If `α` fixes the place `P`, it acts on its residue field `k`
as the identity, since it is `k`-linear. So if `t ∈ O_P`, then `α t - t` lies in the maximal ideal
of `O_P`, and `P` is a zero of `α t - t ≠ 0`. Otherwise `P` is a pole of `t`. A nonzero function
has only finitely many zeros and poles (H. Stichtenoth, *Algebraic Function Fields and Codes*,
2nd ed., GTM 254, Springer, 2009, Corollary 1.3.4).

Searched Mathlib, openai/math, TauCeti and the WeilCurves port. The WeilCurves port has the
finiteness of zeros and poles (`WeilCurves.FunctionField.Place.finite_setOf_ord_pos`). TauCeti
has a quantitative form for its own places: an automorphism fixing `2g + 3` rational places is
the identity (`TauCeti.eq_one_of_two_mul_genus_add_three_le_card`, Stichtenoth, Exercise 3.17).
That module is not among the compiled dependencies of this project. -/
theorem finite_setOf_forall_apply_mem_iff {α : L ≃ₐ[k] L} (hα : α ≠ 1) :
    {P : WeilCurves.FunctionField.Place k L | ∀ x, α x ∈ P.1 ↔ x ∈ P.1}.Finite := by
  obtain ⟨t, ht⟩ : ∃ t, α t ≠ t := by
    by_contra! h
    exact hα (AlgEquiv.ext h)
  refine ((WeilCurves.FunctionField.Place.finite_setOf_ord_pos (k := k) (α t - t)).union
    (WeilCurves.FunctionField.Place.finite_setOf_notMem (k := k) t)).subset fun P hP ↦ ?_
  by_cases htP : t ∈ P.1
  · refine Or.inl ((P.ord_pos_iff).mpr ⟨sub_ne_zero.mpr ht, ?_⟩)
    -- `α` preserves the maximal ideal of `O_P`.
    have hnon (y : L) (hy : y ∈ P.1.nonunits) : α y ∈ P.1.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff_or] at hy ⊢
      refine hy.imp (fun h ↦ by rw [h, map_zero]) fun h h' ↦ h ?_
      rw [← map_inv₀] at h'
      exact (hP _).mp h'
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_nonunits P htP
    have h1 := hnon _ hc
    rw [map_sub, AlgEquiv.commutes] at h1
    have h2 := sub_mem h1 hc
    rwa [sub_sub_sub_cancel_right] at h2
  · exact Or.inr htP

end SectionConjecture.Standard
