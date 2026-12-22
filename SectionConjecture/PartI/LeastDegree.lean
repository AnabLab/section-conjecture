import Mathlib

/-!
# Independence by considering the least degree

Both Prop 4.4 (`prop:splitrank`, last paragraph: "Their corresponding outputs are independent by
considering the least degree in any relation") and Lemma 5.2 (`lem:approx`: "This proves the rank
bound first on associated graded spaces, then modulo `p`") pass from independence of leading
terms in the graded pieces `F^d / F^{d+1}` of a decreasing filtration to independence of the
vectors themselves. We prove this principle for a finite family; no separatedness of the
filtration is needed.
-/

namespace SectionConjecture

variable {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [Fintype ι]

/-- **Least-degree independence.** Let `F` be a decreasing filtration of `W` and let `w i ∈ F (deg i)`.
Suppose that for each `d`, the `w i` of degree `d` are independent modulo `F (d + 1)`. Then the
family `w` is linearly independent. -/
theorem linearIndependent_of_leading (F : ℕ → Submodule k W) (hF : Antitone F) (w : ι → W)
    (deg : ι → ℕ) (hw : ∀ i, w i ∈ F (deg i))
    (hgr : ∀ (d : ℕ) (c : ι → k), (∀ i, c i ≠ 0 → deg i = d) →
      ∑ i, c i • w i ∈ F (d + 1) → c = 0) :
    LinearIndependent k w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  obtain ⟨i₀, hi₀, hmin⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image deg
    ⟨i₁, by simpa using hi₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmin
  set d := deg i₀
  let c : ι → k := fun i => if deg i = d then g i else 0
  have hsplit : ∑ i, c i • w i = -∑ i, (if deg i = d then 0 else g i) • w i := by
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c]
    split_ifs <;> simp
  have hmem : ∑ i, c i • w i ∈ F (d + 1) := by
    rw [hsplit]
    refine neg_mem (Submodule.sum_mem _ fun i _ => ?_)
    split_ifs with h
    · simp
    · by_cases hgi : g i = 0
      · simp [hgi]
      · have hle : d < deg i := lt_of_le_of_ne (hmin i hgi) (Ne.symm h)
        exact Submodule.smul_mem _ _ (hF (Nat.succ_le_of_lt hle) (hw i))
  have hc := hgr d c (fun i hi => by
    simp only [c] at hi
    split_ifs at hi with h
    · exact h
    · exact absurd rfl hi) hmem
  have := congrFun hc i₀
  simp only [c, Pi.zero_apply, d, ↓reduceIte] at this
  exact hi₀ this

/-- **Filtered rank dominates graded rank.** If the images `φ (v i)` have leading terms that are
independent in each graded piece, then `φ` has rank at least the number of `v i`. -/
theorem card_le_finrank_range_of_leading {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k W] (φ : V →ₗ[k] W) (F : ℕ → Submodule k W) (hF : Antitone F)
    (v : ι → V) (deg : ι → ℕ) (hw : ∀ i, φ (v i) ∈ F (deg i))
    (hgr : ∀ (d : ℕ) (c : ι → k), (∀ i, c i ≠ 0 → deg i = d) →
      ∑ i, c i • φ (v i) ∈ F (d + 1) → c = 0) :
    Fintype.card ι ≤ Module.finrank k (LinearMap.range φ) := by
  have hli := linearIndependent_of_leading F hF (fun i => φ (v i)) deg hw hgr
  rw [← finrank_span_eq_card hli]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨v i, rfl⟩

end SectionConjecture

