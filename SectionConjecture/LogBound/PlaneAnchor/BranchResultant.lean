import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

/-- A nonvanishing derivative resultant enumerates the roots. Its value
uses all ordered pairs in any enumeration, even in degrees zero and one. -/
theorem branch_resultant (P : Polynomial ℂ) {m : ℕ} (hd : P.natDegree = m)
    (hp : P ≠ 0) (h : P.resultant P.derivative m (m - 1) ≠ 0) :
    (∃ z : Fin m → ℂ, Function.Injective z ∧
      ∀ a, P.eval a = 0 ↔ ∃ i, z i = a) ∧
    ∀ z : Fin m → ℂ, Function.Injective z → (∀ i, P.IsRoot (z i)) →
      P.resultant P.derivative m (m - 1) =
        P.leadingCoeff ^ (m - 1 + m) *
          ∏ ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2}, (z ij.val.1 - z ij.val.2) := by
  classical
  have hs : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = m := by rw [← hd, hs.natDegree_eq_card_roots]
  have hres : P.resultant P.derivative m (m - 1) =
      P.leadingCoeff ^ (m - 1) * (P.roots.map fun a => P.derivative.eval a).prod := by
    have := Polynomial.resultant_eq_prod_eval P P.derivative (m - 1)
      (hd ▸ Polynomial.natDegree_derivative_le P) hs
    rwa [hd] at this
  have hder : ∀ a ∈ P.roots, P.derivative.eval a ≠ 0 := by
    intro a ha h0
    apply h
    rw [hres, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, h0⟩), mul_zero]
  have hnd : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra hlt
    rw [not_le, Polynomial.count_roots] at hlt
    obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).1 hlt
    exact hder a ((Polynomial.mem_roots hp).2 h1) h2
  have hroots : ∀ z : Fin m → ℂ, Function.Injective z → (∀ i, P.IsRoot (z i)) →
      Finset.univ.val.map z = P.roots := by
    intro z hz hr
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset ((Finset.univ : Finset (Fin m)).nodup.map hz)]
      intro a ha
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (Polynomial.mem_roots hp).2 (hr i)
    · simp [hcard]
  refine ⟨?_, fun z hz hr => ?_⟩
  · have hc : Fintype.card P.roots.toFinset = m := by
      rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, hcard]
    let e := Fintype.equivFinOfCardEq hc
    refine ⟨fun i => (e.symm i : ℂ), fun i j hij => e.symm.injective (Subtype.ext hij),
      fun a => ⟨fun ha => ⟨e ⟨a, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 ha)⟩,
        by simp⟩, ?_⟩⟩
    rintro ⟨i, rfl⟩
    exact (Polynomial.mem_roots hp).1 (Multiset.mem_toFinset.1 (e.symm i).2)
  · have hP : P = Polynomial.C P.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
      conv_lhs => rw [hs.eq_prod_roots, ← hroots z hz hr]
      rw [Multiset.map_map, Finset.prod_map_val]
      rfl
    have hev : ∀ i, P.derivative.eval (z i) =
        P.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
      intro i
      conv_lhs => rw [hP]
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        ← Finset.mul_prod_erase Finset.univ
          (fun j => Polynomial.X - Polynomial.C (z j)) (Finset.mem_univ i)]
      simp [Polynomial.derivative_mul, Polynomial.eval_prod]
    have key : ∏ ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2}, (z ij.val.1 - z ij.val.2) =
        ∏ i, ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
      rw [← Finset.prod_subtype (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 ≠ ij.2)
        (p := fun ij : Fin m × Fin m => ij.1 ≠ ij.2) (by simp)
        (fun ij : Fin m × Fin m => z ij.1 - z ij.2)]
      exact Finset.prod_finset_product _ _ _ (by simp [ne_comm])
    rw [hres, ← hroots z hz hr, Multiset.map_map, Finset.prod_map_val, key]
    simp only [Function.comp_apply, hev, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_add, mul_assoc]

end SectionConjecture.LogBound.PlaneAnchor.Comb
