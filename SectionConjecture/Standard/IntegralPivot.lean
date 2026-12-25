import Mathlib.NumberTheory.Padics.Complex

/-!
# Integral pivot coordinates

For the connected–étale sequence in draft §4, `splitlocal.tex` l.15–23, one can impose
translation invariance on linear combinations of integral functions at a finite level.
The pivot coordinates determine the coefficient vector uniquely. Consequently, if
inertia acts entrywise and preserves the solutions, it fixes each normalized row.
-/

namespace SectionConjecture.Standard

open IsUltrametricDist

/-- Clearing pivot coordinates preserves the unit ball, as needed for the integral
functions in draft §4, `splitlocal.tex` l.15–23. -/
private lemma norm_sub_pivot_sum_le_one {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Type} {s : Finset ι} {u : ι → K} {e : ι → ι → K}
    (hu : ∀ j, ‖u j‖ ≤ 1) (he : ∀ i ∈ s, ∀ j, ‖e i j‖ ≤ 1) (j : ι) :
    ‖u j - ∑ i ∈ s, u i * e i j‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (norm_add_le_max _ _).trans (max_le (hu j) ?_)
  rw [norm_neg]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans (he i hi j)

/-- For draft §4, `splitlocal.tex` l.15–23, choose pivots inside a common finite
support. Removing a pivot restricts the family to vectors vanishing there. -/
private lemma exists_integral_pivots_of_support {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Type} [DecidableEq ι] (t : Finset ι) (W : (ι → K) → Prop)
    (hdiv : ∀ v, W v → ∀ i, v i ≠ 0 → W (fun j ↦ v j / v i))
    (hsub : ∀ v, W v → ∀ (s : Finset ι) (e : ι → ι → K), (∀ i ∈ s, W (e i)) →
      W (fun j ↦ v j - ∑ i ∈ s, v i * e i j))
    (ht : ∀ v, W v → ∀ j, v j ≠ 0 → j ∈ t) :
    ∃ (s : Finset ι) (e : ι → ι → K), s ⊆ t ∧ (∀ i ∈ s, W (e i)) ∧
      (∀ i ∈ s, ∀ j, ‖e i j‖ ≤ 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, e i j = if i = j then 1 else 0) ∧
      ∀ v, W v → ∀ j, v j = ∑ i ∈ s, v i * e i j := by
  induction t using Finset.eraseInduction generalizing W with | H t ih
  by_cases h : ∀ v, W v → ∀ j, v j = 0
  · exact ⟨∅, 0, by simpa using h⟩
  push Not at h
  obtain ⟨v, hv, k, hk⟩ := h
  have hkt := ht v hv k hk
  obtain ⟨a, ha, hmax⟩ := t.exists_max_image (fun j ↦ ‖v j‖) ⟨k, hkt⟩
  have hva := norm_pos_iff.mp ((norm_pos_iff.mpr hk).trans_le (hmax k hkt))
  let u (j : ι) := v j / v a
  have hu : W u := hdiv v hv a hva
  have hua : u a = 1 := div_self hva
  have hu_norm (j : ι) : ‖u j‖ ≤ 1 := by
    unfold u
    rw [norm_div]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    by_cases hj : v j = 0
    · rw [hj, norm_zero]
      exact norm_nonneg _
    exact hmax j (ht v hv j hj)
  -- Both operations preserve the new zero at a.
  have step := ih a ha (fun w ↦ W w ∧ w a = 0)
  obtain ⟨s, e, hs, he, he_norm, he_eq, expand⟩ := step
    (fun w hw i hi ↦ ⟨hdiv w hw.1 i hi, by simp only [hw.2, zero_div]⟩)
    (fun w hw r f hf ↦ ⟨hsub w hw.1 r f (fun i hi ↦ (hf i hi).1), by
      dsimp only
      rw [Finset.sum_eq_zero (fun i hi ↦ by rw [(hf i hi).2, mul_zero]), sub_zero, hw.2]⟩)
    (fun w hw j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj (h ▸ hw.2), ht w hw.1 j hj⟩)
  obtain ⟨hst, has⟩ := Finset.subset_erase.mp hs
  -- Clear the old pivot columns in the new row.
  let b (j : ι) := u j - ∑ i ∈ s, u i * e i j
  have hb : W b := hsub u hu s e (fun i hi ↦ (he i hi).1)
  have hba : b a = 1 := by
    unfold b
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [(he i hi).2, mul_zero]), sub_zero, hua]
  have hbs (j : ι) (hj : j ∈ s) : b j = 0 := by
    unfold b
    rw [Finset.sum_eq_single_of_mem j hj, he_eq j hj j hj, ite_eq_left rfl, mul_one, sub_self]
    intro i hi hij
    rw [he_eq i hi j hj, ite_eq_right hij, mul_zero]
  let f (i : ι) := if i = a then b else e i
  have hfa : f a = b := ite_eq_left rfl
  have hne (i : ι) (hi : i ∈ s) : i ≠ a := ne_of_mem_of_not_mem hi has
  have hfs (i : ι) (hi : i ∈ s) : f i = e i := ite_eq_right (hne i hi)
  refine ⟨insert a s, f, Finset.insert_subset ha hst, ?_, ?_, ?_, ?_⟩
  · rw [Finset.forall_mem_insert, hfa]
    exact ⟨hb, fun i hi ↦ (hfs i hi).symm ▸ (he i hi).1⟩
  · rw [Finset.forall_mem_insert, hfa]
    refine ⟨norm_sub_pivot_sum_le_one hu_norm he_norm, fun i hi ↦ ?_⟩
    rw [hfs i hi]
    exact he_norm i hi
  · rw [Finset.forall_mem_insert, hfa, Finset.forall_mem_insert]
    refine ⟨⟨by simpa using hba, fun j hj ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [hbs j hj, ite_eq_right (hne j hj).symm]
    · rw [hfs i hi, Finset.forall_mem_insert, ite_eq_right (hne i hi)]
      exact ⟨(he i hi).2, he_eq i hi⟩
  · intro w hw j
    -- Subtracting the new row leaves all the old pivot coordinates unchanged.
    have hw' : W (fun i ↦ w i - w a * b i) := by
      simpa only [Finset.sum_singleton] using hsub w hw {a} (fun _ ↦ b) (fun _ _ ↦ hb)
    rw [Finset.sum_insert has, hfa, ← sub_eq_iff_eq_add']
    refine (expand _ ⟨hw', by simp [hba]⟩ j).trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [hbs i hi, mul_zero, sub_zero, hfs i hi]

/-- For the finite-level coordinates in draft §4, `splitlocal.tex` l.15–23, choose
integral rows with an identity submatrix so that every vector in `W` expands with
its pivot entries as coefficients. The two closure properties allow `W` to include
an algebraicity condition on its entries. -/
theorem exists_integral_pivots {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : (ι → K) → Prop)
    (hdiv : ∀ v, W v → ∀ i, v i ≠ 0 → W (fun j ↦ v j / v i))
    (hsub : ∀ v, W v → ∀ (s : Finset ι) (e : ι → ι → K), (∀ i ∈ s, W (e i)) →
      W (fun j ↦ v j - ∑ i ∈ s, v i * e i j)) :
    ∃ (s : Finset ι) (e : ι → ι → K), (∀ i ∈ s, W (e i)) ∧
      (∀ i ∈ s, ∀ j, ‖e i j‖ ≤ 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, e i j = if i = j then 1 else 0) ∧
      ∀ v, W v → ∀ j, v j = ∑ i ∈ s, v i * e i j := by
  obtain ⟨s, e, _, h⟩ := exists_integral_pivots_of_support Finset.univ W hdiv hsub
    (fun _ _ j _ ↦ Finset.mem_univ j)
  exact ⟨s, e, h⟩

end SectionConjecture.Standard
