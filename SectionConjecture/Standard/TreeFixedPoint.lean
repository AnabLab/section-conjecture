import Mathlib

/-!
# Fixed vertices of colored trees

In Pop–Stix, arXiv:1111.1354v1, §5.2, Theorem 27 and Lemmas 32–33 (p. 20),
the fiber over a fixed point of the stable model can be a tree of projective
lines. In the barycentric subdivision of its dual tree, the two colors
distinguish components from nodes.
-/

namespace SectionConjecture.Standard

/-- All color-preserving automorphisms of a finite properly two-colored tree
fix a common vertex. In the setting of Pop–Stix, §5.2, Lemmas 32–33, this
gives an invariant component or a fixed node. -/
theorem exists_fixed_vertex_of_colored_tree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (c : V → Bool) (hc : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) :
    ∃ v : V, ∀ e : G ≃g G, (∀ w, c (e w) = c w) → e v = v := by
  induction V using Finite.induction_subsingleton_or_nontrivial with
  | hbase =>
    obtain ⟨v⟩ := hG.connected.nonempty
    exact ⟨v, fun _ _ => Subsingleton.elim _ _⟩
  | hstep V ih =>
    classical
    have := Fintype.ofFinite V
    obtain ⟨u, hu⟩ := hG.exists_vert_degree_one_of_nontrivial
    -- Remove the leaves of just one color so that the neighbor of u survives.
    let S := {v : V | ¬ (G.degree v = 1 ∧ c v = c u)}
    have huS : u ∉ S := fun h => h ⟨hu, rfl⟩
    have hS : (G.induce S).IsTree := by
      obtain ⟨w, huw, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
      have : Nonempty S := ⟨⟨w, fun h => hc huw h.2.symm⟩⟩
      refine ⟨⟨hG.preconnected.induce_of_degree_eq_one ?_⟩, hG.isAcyclic.induce S⟩
      intro v hv x hx y hy
      have hleaf : G.degree v = 1 ∧ c v = c u := not_not.mp hv
      exact (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf.1).unique hx hy
    obtain ⟨v, hv⟩ := ih S (Finite.card_subtype_lt huS) (G.induce S) hS
      (fun w => c w) (fun _ _ h => hc h)
    refine ⟨v, fun e he => ?_⟩
    have hbij : Set.BijOn e S S := by
      refine e.toEquiv.bijOn fun x => ?_
      change e x ∈ S ↔ x ∈ S
      simp [S, he]
    exact congrArg Subtype.val (hv (e.induce hbij) fun w => he w)

end SectionConjecture.Standard
