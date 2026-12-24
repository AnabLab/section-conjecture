import Mathlib

/-!
# Invariant support of the tame inertia line

In Pop–Stix, arXiv:1111.1354v1, Theorem 27, §5.2, pp. 19–20, the components
through the center form a set `S` of size one or two. The argument uses
independence of the component inertia subspaces and a common tame inertia
line (Proposition 4 and Lemmas 30–31). Every translate of `S` contains
the index of any nonzero component of a vector on this line. This excludes
the triangle case, since the three edges have no common vertex.
-/

namespace SectionConjecture.Standard

/-- In the support argument of Pop–Stix, §5.2, Theorem 27, if the sum over
each translate of `S` contains a nonzero vector on the same line, then
`S` contains a whole orbit. Only the index set needs a group action. -/
theorem exists_invariant_inertia_support {G C K V : Type*} [Group G] [MulAction G C]
    [Field K] [AddCommGroup V] [Module K V] (I : C → Submodule K V) (hi : iSupIndep I)
    (f : K →ₗ[K] V) (hf : f ≠ 0) (S : Finset C)
    (hs : ∀ g : G, ∃ z : K, z ≠ 0 ∧ f z ∈ ⨆ i ∈ S, I (g • i)) :
    ∃ T : Finset C, T.Nonempty ∧ T ⊆ S ∧ ∀ (g : G) (i : C), g • i ∈ T ↔ i ∈ T := by
  classical
  have hf1 : f 1 ≠ 0 := fun h => hf (LinearMap.ext_ring h)
  have hmem (g : G) : f 1 ∈ ⨆ i ∈ S, I (g • i) := by
    obtain ⟨z, hz, h⟩ := hs g
    rw [← Submodule.smul_mem_iff _ hz, ← map_smul, smul_eq_mul, mul_one]
    exact h
  have hS : f 1 ∈ ⨆ i ∈ S, I i := by simpa only [one_smul] using hmem 1
  obtain ⟨u, hu⟩ := (Submodule.mem_iSup_finset_iff_exists_sum I (f 1)).mp hS
  obtain ⟨i, hiS, hui⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu.trans_ne hf1)
  -- The nonzero summand at i cannot be supplied by the other subspaces.
  let J := ⨆ j ≠ i, I j
  have hnot : f 1 ∉ J := by
    have hrest : ∑ j ∈ S.erase i, (u j : V) ∈ J := by
      refine J.sum_mem fun j hj => ?_
      exact Submodule.mem_iSup_of_mem j <|
        Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 (u j).property
    rw [← hu, ← Finset.add_sum_erase _ _ hiS, J.add_mem_iff_left hrest]
    exact fun h => hui (Submodule.disjoint_def.mp (hi i) _ (u i).property h)
  have horbit : MulAction.orbit G i ⊆ (S : Set C) := by
    rintro _ ⟨g, rfl⟩
    change g • i ∈ S
    by_contra h
    have hle : (⨆ j ∈ S, I (g⁻¹ • j)) ≤ J := by
      refine iSup₂_le fun j hj => le_iSup₂_of_le (g⁻¹ • j) ?_ le_rfl
      exact fun he => h ((inv_smul_eq_iff.mp he) ▸ hj)
    exact hnot (hle (hmem g⁻¹))
  have hfin := S.finite_toSet.subset horbit
  refine ⟨hfin.toFinset, hfin.toFinset_nonempty.mpr (MulAction.nonempty_orbit i),
    fun _ hj => horbit (hfin.mem_toFinset.mp hj), ?_⟩
  intro g j
  simp only [hfin.mem_toFinset, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]

end SectionConjecture.Standard
