import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-!
# Unit directions with distinct residues

Lemma 23.3, after (23.6). The second grid, used to recover
coefficients on small translated disks, needs arbitrarily many
elements of distinct nonzero residue. Construct them directly over
an algebraically closed ultrametric field.
-/

open scoped NormedField Valued
open IsUltrametricDist

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

open Polynomial in
/-- A new residue class is given by a root of the product of the
linear factors minus one. Include zero among the forbidden residues. -/
theorem fresh [IsAlgClosed K] (s : Finset K) (h0 : (0 : K) ∈ s)
    (hs : ∀ x ∈ s, ‖x‖ ≤ 1) : ∃ t : K, ∀ x ∈ s, ‖t - x‖ = 1 := by
  let P : Polynomial K := (∏ y ∈ s, (X - C y)) - C 1
  have hpos := Finset.card_pos.mpr (show s.Nonempty from ⟨0, h0⟩)
  have hd : P.natDegree ≠ 0 := by
    unfold P
    rw [natDegree_sub_C,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simpa using hpos.ne'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (by
    simpa using degree_ne_of_natDegree_ne hd)
  have hp : ∏ y ∈ s, ‖t - y‖ = 1 := by
    rw [← norm_prod]
    have h : ∏ y ∈ s, (t - y) = 1 := by
      simpa [P, IsRoot, Polynomial.eval_prod, sub_eq_zero] using ht
    rw [h, norm_one]
  have hle : ‖t‖ ≤ 1 := by
    by_contra! h
    have he (y : K) (hy : y ∈ s) : ‖t - y‖ = ‖t‖ := by
      have hl : ‖-y‖ < ‖t‖ := by rw [norm_neg]; exact lt_of_le_of_lt (hs y hy) h
      rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm hl.ne', max_eq_left hl.le]
    rw [Finset.prod_congr rfl he, Finset.prod_const] at hp
    exact (one_lt_pow₀ h hpos.ne').ne' hp
  have hbound (y : K) (hy : y ∈ s) : ‖t - y‖₊ ≤ 1 := by
    change ‖t - y‖ ≤ (1 : ℝ)
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hle (by rw [norm_neg]; exact hs y hy))
  have hprod : ∏ y ∈ s, ‖t - y‖₊ = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_prod]
    exact hp
  exact ⟨t, fun y hy => congrArg NNReal.toReal
    ((Finset.prod_eq_one_iff_of_le_one hbound).mp hprod y hy)⟩

/-- A list of any prescribed length on the unit sphere. -/
theorem directions (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] (L : ℕ) :
    ∃ u : Fin L → K, (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → ‖u i - u j‖ = 1 := by
  classical
  induction L with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ L ih =>
    obtain ⟨u, hu, he⟩ := ih
    let s := insert 0 (Finset.univ.image u)
    have h0 : (0 : K) ∈ s := Finset.mem_insert_self ..
    obtain ⟨t, ht⟩ := fresh s h0 (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · simp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (hu i).le)
    have htu (i : Fin L) : ‖t - u i‖ = 1 :=
      ht _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    refine ⟨Fin.cons t u, ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · simpa using ht 0 h0
      · simpa using hu _
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simpa using htu _
      · rw [norm_sub_rev]
        simpa using htu _
      · simpa using he _ _ (fun h => hij (congrArg Fin.succ h))

/-- Distinct unit residues give the injectivity needed by the
multiplicity estimate over the residue field. -/
theorem residue_injective {L : ℕ} (u : Fin L → 𝒪[K])
    (h : ∀ i j, i ≠ j → ‖(u i : K) - (u j : K)‖ = 1) :
    Function.Injective (IsLocalRing.residue 𝒪[K] ∘ u) := by
  intro i j he
  by_contra hij
  have hx : IsUnit (u i - u j) := Valued.integer.isUnit_iff_norm_eq_one.mpr (h _ _ hij)
  apply IsLocalRing.notMem_maximalIdeal.mpr hx
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
  exact sub_eq_zero.mpr he

end
end SectionConjecture.LogBound.UnitGrid
