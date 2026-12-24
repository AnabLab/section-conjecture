import TauCeti.Topology.Algebra.Group.Generation

/-!
# Topological finite generation of extensions

Let `f : G →* Q` be a continuous surjective homomorphism from a compact group onto a Hausdorff
group. If `Q` and the kernel of `f` are topologically finitely generated, so is `G`: lifts of
generators of `Q`, together with generators of the kernel, generate a dense subgroup. The closure
`H` of the subgroup they generate is compact, so its image is closed; that image contains a dense
subgroup of `Q`, so it is all of `Q`. As `H` also contains the kernel, `H = G`.

The draft uses this in §5 (`splitglobal.tex` l.104–105 and l.288–295) for the local group `Π_v`,
an extension of `G_k` by `Δ` (`isTopologicallyFinitelyGenerated_localGroup`).

* `isTopologicallyFinitelyGenerated_range`: the range of a continuous homomorphism out of a
  topologically finitely generated group is topologically finitely generated.
* `isTopologicallyFinitelyGenerated_of_ker`: the extension statement above.
-/

namespace SectionConjecture

open TauCeti

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- The range of a continuous homomorphism out of a topologically finitely generated group, with
the subspace topology, is topologically finitely generated. -/
theorem isTopologicallyFinitelyGenerated_range (hG : IsTopologicallyFinitelyGenerated G)
    {f : G →* Q} (hf : Continuous f) : IsTopologicallyFinitelyGenerated f.range :=
  hG.of_surjective (f := f.rangeRestrict) (hf.subtype_mk _) f.rangeRestrict_surjective

/-- **Extensions of topologically finitely generated groups.** Let `f : G →* Q` be a continuous
surjective homomorphism from a compact group onto a Hausdorff group. If `Q` and the kernel of `f`
are topologically finitely generated, so is `G`: lifts of generators of `Q` together with
generators of the kernel generate a dense subgroup of `G`. -/
theorem isTopologicallyFinitelyGenerated_of_ker [CompactSpace G] [T2Space Q] {f : G →* Q}
    (hf : Continuous f) (hsurj : Function.Surjective f) (hQ : IsTopologicallyFinitelyGenerated Q)
    (hker : IsTopologicallyFinitelyGenerated f.ker) : IsTopologicallyFinitelyGenerated G := by
  obtain ⟨s, hs⟩ := hQ
  obtain ⟨u, hu⟩ := hker
  choose g hg using hsurj
  refine ((s.finite_toSet.image g).union
    (u.finite_toSet.image Subtype.val)).isTopologicallyFinitelyGenerated ?_
  set H := (Subgroup.closure (g '' s ∪ Subtype.val '' (u : Set f.ker))).topologicalClosure
  have hHc : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have hsub : g '' s ∪ Subtype.val '' (u : Set f.ker) ⊆ H := fun x hx ↦
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  -- The kernel lies in `H`: its generators do, and `H` is closed.
  have hkerH : f.ker ≤ H := by
    have h : (Subgroup.closure (u : Set f.ker)).topologicalClosure ≤ H.comap f.ker.subtype :=
      Subgroup.topologicalClosure_minimal _
        ((Subgroup.closure_le _).mpr fun y hy ↦ hsub (Or.inr ⟨y, hy, rfl⟩))
        (hHc.preimage continuous_subtype_val)
    intro x hx
    exact h (hu ▸ Subgroup.mem_top (⟨x, hx⟩ : f.ker))
  -- The image of `H` is compact, hence closed, and contains the generators of `Q`.
  have hmap : H.map f = ⊤ := by
    have hclosed : IsClosed (H.map f : Set Q) := by
      rw [Subgroup.coe_map]
      exact (hHc.isCompact.image hf).isClosed
    rw [eq_top_iff, ← hs]
    exact Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).mpr fun q hq ↦ ⟨g q, hsub (Or.inl ⟨q, hq, rfl⟩), hg q⟩) hclosed
  -- `H = H ⊔ ker f = f⁻¹ (f H) = f⁻¹ Q = G`.
  rw [← sup_eq_left.mpr hkerH, ← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]

end SectionConjecture
