import Mathlib.Topology.KrullDimension

/-!
# Krull dimension of a closed image

For a proper morphism in §11 we use the dimension bound on its source.
Lift the generic point of each irreducible closed set through the
image. The closures of these lifts give strict steps in the source.
-/

open TopologicalSpace Topology Order

namespace SectionConjecture.AV

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {n : ℕ}

section

variable [QuasiSober Y]

theorem lift_irreducible (hf : Continuous f) (hc : IsClosedMap f)
    {S : Set X} (hs : IsClosed S) (D : IrreducibleCloseds Y)
    (hd : (D : Set Y) ⊆ f '' S) :
    ∃ C : IrreducibleCloseds X, (C : Set X) ⊆ S ∧ f '' (C : Set X) = D := by
  have hg := D.isIrreducible.isGenericPoint_genericPoint D.isClosed
  obtain ⟨x, hx, he⟩ := hd hg.mem
  refine ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩,
    closure_minimal (Set.singleton_subset_iff.mpr hx) hs, ?_⟩
  change f '' closure {x} = (D : Set Y)
  apply Set.Subset.antisymm
  · apply (image_closure_subset_closure_image hf).trans
    rw [Set.image_singleton, he, hg.def]
  · rw [← hg.def, ← he]
    exact closure_minimal (Set.singleton_subset_iff.mpr
      ⟨x, subset_closure (Set.mem_singleton _), rfl⟩) (hc _ isClosed_closure)

theorem height_closed_image (hf : Continuous f) (hc : IsClosedMap f)
    {C : IrreducibleCloseds X} {D : IrreducibleCloseds Y}
    (he : f '' (C : Set X) = D) (h : height C ≤ n) : height D ≤ n := by
  induction n generalizing C D with
  | zero =>
    refine height_le_coe_iff.mpr fun E hE => ?_
    obtain ⟨A, ha, hA⟩ := lift_irreducible hf hc C.isClosed E (he.symm ▸ hE.le)
    have hl : A < C := lt_of_le_of_ne ha (by
      rintro rfl; exact hE.ne (SetLike.coe_injective (hA.symm.trans he)))
    have hzero := height_le_coe_iff.mp h _ hl
    simp at hzero
  | succ m ih =>
    refine height_le_coe_iff.mpr fun E hE => ?_
    obtain ⟨A, ha, hA⟩ := lift_irreducible hf hc C.isClosed E (he.symm ▸ hE.le)
    have hl : A < C := lt_of_le_of_ne ha (by
      rintro rfl; exact hE.ne (SetLike.coe_injective (hA.symm.trans he)))
    rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff]
    apply ih hA
    simpa only [Nat.cast_succ, ENat.lt_natCast_add_one_iff] using height_le_coe_iff.mp h _ hl

theorem topologicalKrullDim_surjection (hf : Continuous f) (hc : IsClosedMap f)
    (h : Function.Surjective f) (hX : topologicalKrullDim X ≤ (n : WithBot ℕ∞)) :
    topologicalKrullDim Y ≤ (n : WithBot ℕ∞) := by
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_height]
  refine iSup_le fun D => ?_
  obtain ⟨C, _, he⟩ := lift_irreducible hf hc isClosed_univ D (by
    rw [Set.image_univ, Set.range_eq_univ.mpr h]; exact Set.subset_univ _)
  exact WithBot.coe_le_coe.mpr (height_closed_image hf hc he
    (WithBot.coe_le_coe.mp ((height_le_krullDim C).trans hX)))

theorem topologicalKrullDim_range (hf : Continuous f) (hc : IsClosedMap f)
    (hX : topologicalKrullDim X ≤ (n : WithBot ℕ∞)) :
    topologicalKrullDim (Set.range f) ≤ (n : WithBot ℕ∞) := by
  have : QuasiSober (Set.range f) :=
    (IsClosedEmbedding.subtypeVal hc.isClosed_range).quasiSober
  exact topologicalKrullDim_surjection hf.rangeFactorization
    (hc.codRestrict (s := Set.range f) fun x => ⟨x, rfl⟩) Set.rangeFactorization_surjective hX

end
end SectionConjecture.AV
