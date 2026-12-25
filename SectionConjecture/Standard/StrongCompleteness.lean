import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Group.Generation

/-!
# Strong completeness of finitely generated profinite groups

Nikolov and Segal proved that in a topologically finitely generated profinite group every
subgroup of finite index is open. So every homomorphism from such a group to a finite group is
continuous.

The draft uses this implicitly in §5 (`splitglobal.tex` l.328–337): the local group `Π_v` is
topologically finitely generated (it is an extension of `G_k` by `Δ`), so it acts continuously on
the finite set `Γ/P` through any homomorphism `Π_v → Γ`, also one not known to be continuous.
-/

namespace SectionConjecture.Standard

open TauCeti

/-- **Standard result.** Strong completeness (Nikolov–Segal): in a topologically finitely
generated profinite group every subgroup of finite index is open. N. Nikolov and D. Segal,
*On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of
Math. 165 (2007), 171–238, Theorem 1.1. For finitely generated pro-`p` groups this is due to
Serre; see J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic Pro-p Groups*, 2nd
ed., Cambridge 1999, Theorem 1.17.

Searched Mathlib, TauCeti and openai/math for "Nikolov", "strong completeness", "strongly
complete" and for finite-index subgroups of finitely generated profinite groups: none states it.
TauCeti has the converse direction for open subgroups
(`TauCeti.IsTopologicallyFinitelyGenerated.of_openSubgroup`). -/
theorem isOpen_of_finiteIndex {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : IsTopologicallyFinitelyGenerated G) (H : Subgroup G) [H.FiniteIndex] :
    IsOpen (H : Set G) := by
  sorry

end SectionConjecture.Standard
