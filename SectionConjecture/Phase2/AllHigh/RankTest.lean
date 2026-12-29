import SectionConjecture.Phase2.AllHigh.LinearAlgebra

/-!
# Rank specialization in one factor

For the rank comparison in the proof of `lem:ax-product` in §3 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), fix the tangent spaces at all but one factor.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.AllHigh

open Module

/-- With all other factors fixed, the rank on the product is controlled by one intersection in
the varying factor. The testing subspace is the projection of the kernel with the constraint
on that factor removed. -/
theorem exists_rank_test {s : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : Fin s → Submodule ℂ V) (g : (Fin s → V) →ₗ[ℂ] E) (j : Fin s) :
    ∃ W : Submodule ℂ V, ∀ T' : Fin s → Submodule ℂ V,
      (∀ i, i ≠ j → T' i = T i) → finrank ℂ (T' j) = finrank ℂ (T j) →
      finrank ℂ (T' j ⊓ W : Submodule ℂ V) ≤ finrank ℂ (T j ⊓ W : Submodule ℂ V) →
      finrank ℂ ((Submodule.pi Set.univ T).map g) ≤
        finrank ℂ ((Submodule.pi Set.univ T').map g) := by
  let P : (Fin s → V) →ₗ[ℂ] V := LinearMap.proj j
  let K : Submodule ℂ (Fin s → V) :=
    LinearMap.ker g ⊓ Submodule.pi Set.univ (fun i ↦ if i = j then ⊤ else T i)
  let W : Submodule ℂ V := K.map P
  let S (U : Fin s → Submodule ℂ V) := Submodule.pi Set.univ U ⊓ LinearMap.ker g
  have kernel_dimension (U : Fin s → Submodule ℂ V) (off : ∀ i, i ≠ j → U i = T i) :
      finrank ℂ (S U) = finrank ℂ (U j ⊓ W : Submodule ℂ V) +
        finrank ℂ (K ⊓ LinearMap.ker P : Submodule ℂ (Fin s → V)) := by
    have contained : S U ≤ K := by
      intro v hv
      refine ⟨hv.2, fun i _ ↦ ?_⟩
      by_cases hi : i = j
      · simp [hi]
      · simpa only [ite_eq_right hi, off i hi] using hv.1 i (Set.mem_univ i)
    have hmap : (S U).map P = U j ⊓ W := by
      apply le_antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨hv.1 j (Set.mem_univ j), Submodule.mem_map_of_mem (contained hv)⟩
      · rintro x ⟨hx, hw⟩
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
        refine ⟨v, ⟨?_, hv.1⟩, rfl⟩
        intro i _
        by_cases hi : i = j
        · subst i
          exact hx
        · change v i ∈ U i
          rw [off i hi]
          change v i ∈ (T i : Set V)
          simpa only [ite_eq_right hi] using hv.2 i (Set.mem_univ i)
    have hker : S U ⊓ LinearMap.ker P = K ⊓ LinearMap.ker P := by
      apply le_antisymm (inf_le_inf_right _ contained)
      intro v hv
      refine ⟨⟨?_, hv.1.1⟩, hv.2⟩
      intro i _
      by_cases hi : i = j
      · subst i
        have hv₀ : v j = 0 := hv.2
        rw [hv₀]
        exact (U j).zero_mem
      · change v i ∈ U i
        rw [off i hi]
        change v i ∈ (T i : Set V)
        simpa only [ite_eq_right hi] using hv.1.2 i (Set.mem_univ i)
    rw [← hmap, ← hker]
    exact (P.finrank_map_add_finrank_inf_ker (S U)).symm
  refine ⟨W, fun T' off hj hcap ↦ ?_⟩
  have dim_eq : finrank ℂ (Submodule.pi Set.univ T') = finrank ℂ (Submodule.pi Set.univ T) := by
    rw [finrank_submodule_pi, finrank_submodule_pi]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      exact hj
    · rw [off i hi]
  have hker : finrank ℂ (S T') ≤ finrank ℂ (S T) := by
    rw [kernel_dimension T' off, kernel_dimension T (fun _ _ ↦ rfl)]
    exact Nat.add_le_add_right hcap _
  have h₀ := g.finrank_map_add_finrank_inf_ker (Submodule.pi Set.univ T)
  have h₁ := g.finrank_map_add_finrank_inf_ker (Submodule.pi Set.univ T')
  change finrank ℂ ((Submodule.pi Set.univ T).map g) + finrank ℂ (S T) = _ at h₀
  change finrank ℂ ((Submodule.pi Set.univ T').map g) + finrank ℂ (S T') = _ at h₁
  omega

end SectionConjecture.Phase2.AllHigh
