import SectionConjecture.PartI.FiniteSections
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Finitely many continuous splittings of a profinite extension with finite kernel

For draft Theorem 7.5 (`thm:cutoff`, "The twists"): at a finite level the splittings of the
abelian extension form a finite set. Let `π : E → G` be continuous, with `E` profinite and
finite kernel. Some open normal subgroup `N` of `E` meets the kernel trivially, so continuous
sections are recorded by continuous homomorphisms to the finite group `E/N`
(`finite_sections`). If `G` has only finitely many of these, as Hermite–Minkowski gives for
`G_{K,S}`, there are only finitely many continuous sections.
-/

namespace SectionConjecture.PartI

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E]

/-- In a profinite group an open normal subgroup avoids any finite subgroup except at `1`
(draft Theorem 7.5, `thm:cutoff`, "The twists"). -/
theorem exists_openNormalSubgroup_inf_eq_bot (A : Subgroup E) (hA : (A : Set E).Finite) :
    ∃ N : OpenNormalSubgroup E, N.toSubgroup ⊓ A = ⊥ := by
  have hc : IsClosed ((A : Set E) \ {1}) := (hA.subset Set.sdiff_subset).isClosed
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hc.isOpen_compl
    (by simp)
  refine ⟨N, eq_bot_iff.mpr fun x hx => ?_⟩
  have h := hN hx.1
  simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at h
  exact (Subgroup.mem_bot).mpr (h hx.2)

/-- **Finitely many continuous sections** (draft Theorem 7.5, `thm:cutoff`, "The twists":
"At every finite level the possible homomorphisms splitting the abelian extension over
`G_{K,S}` form a finite set, if nonempty"). The hypothesis `hG` is the Hermite–Minkowski
input: finitely many continuous homomorphisms to each finite quotient of `E`. -/
theorem finite_continuous_sections {G : Type*} [Group G] [TopologicalSpace G] (π : E →* G)
    (hA : ((π.ker : Subgroup E) : Set E).Finite)
    (hG : ∀ N : OpenNormalSubgroup E,
      {φ : G →* E ⧸ N.toSubgroup | Continuous φ}.Finite) :
    {s : G →* E | (∀ g, π (s g) = g) ∧ Continuous s}.Finite := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_inf_eq_bot π.ker hA
  refine (finite_sections π N.toSubgroup hN (fun φ => Continuous φ) (hG N)).subset ?_
  rintro s ⟨hs, hc⟩
  exact ⟨hs, (QuotientGroup.continuous_mk (N := N.toSubgroup)).comp hc⟩

end SectionConjecture.PartI
