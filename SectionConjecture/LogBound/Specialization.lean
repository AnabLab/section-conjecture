import SectionConjecture.AbelianVarieties.Locus
import SectionConjecture.LogBound.Statement

/-!
# The uniform cyclic dimension condition and specialization

In §11 we only need the union of the torsion translates containing the
multiples of the point. Working with this closed subset of the original
group over k avoids any assumption of constancy of the connected cyclic
closure as the approximation varies.
-/

open SAV Topology

namespace SectionConjecture

open AV

variable {k : Type} [Field k] {G : AbVar k} {U D W : Set G.sch.left} {m a : ℕ}
  {L : Type} [Field L] [Algebra k L]

/-- Closed union containing the orbit of every one of its algebraic points.
This condition suffices for all uses of cyclic closure in the dimension
comparison. -/
structure StableClosed (G : AbVar k) (W : Set G.sch.left) : Prop where
  closed : IsClosed W
  multiples : ∀ b : G.Point k, image b ∈ W → ∀ n : ℤ, image (n • b) ∈ W

theorem StableClosed.contains {b : G.Point k} (h : StableClosed G W) (hb : image b ∈ W) :
    cyclicComponent b ⊆ connectedComponentIn W (image (0 : G.Point k)) := by
  have hc : cyclicClosure b ⊆ W := by
    refine closure_minimal ?_ h.closed
    rintro _ ⟨n, rfl⟩
    exact h.multiples b hb n
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (zero_mem_cyclicClosure b))
    ((connectedComponentIn_subset _ _).trans hc)

/-- A closed piece D containing the identity, separated by a closed
complement inside W, contains the entire identity component of W. -/
theorem component_subset (hD : IsClosed D) (hrest : IsClosed (W \ D))
    (h0 : image (0 : G.Point k) ∈ D) :
    connectedComponentIn W (image (0 : G.Point k)) ⊆ D := by
  let T := connectedComponentIn W (image (0 : G.Point k))
  have ht : T ⊆ W := connectedComponentIn_subset _ _
  intro x hx
  by_contra hn
  have hw : image (0 : G.Point k) ∈ W := by
    by_contra h
    simp [connectedComponentIn, h] at hx
  have hu : T ⊆ D ∪ (W \ D) :=
    fun y hy => or_iff_not_imp_left.mpr fun h => ⟨ht hy, h⟩
  obtain ⟨z, _, hz, _, hnot⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected T from isPreconnected_connectedComponentIn)
    D (W \ D) hD hrest hu ⟨_, mem_connectedComponentIn hw, h0⟩ ⟨x, hx, ht hx, hn⟩
  exact hnot hz

variable [IsAlgClosed k]

/-- The specialization argument preceding Proposition 11.1 (`prop:kummer2`).
The point in W need only exist over a field extension. -/
theorem UniformCyclicDim.component_le (hu : UniformCyclicDim G U m) (hU : IsLocallyClosed U)
    {y : G.Point L} (hy : image y ∈ U) (hW : StableClosed G W) (hw : image y ∈ W) :
    (m : WithBot ℕ∞) ≤ topologicalKrullDim (connectedComponentIn W (image (0 : G.Point k))) := by
  obtain ⟨b, hb, hyb⟩ := Chart.algebraic_point hU y hy
  have h := hW.contains (hyb.mem_closed hW.closed hw)
  exact (hu b hb).trans (IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- Dimension bound for the piece containing zero in a union of torsion
translates. No lower bound on transcendental points is postulated. -/
theorem UniformCyclicDim.dimension_le (hu : UniformCyclicDim G U m) (hU : IsLocallyClosed U)
    {y : G.Point L} (hy : image y ∈ U) (hW : StableClosed G W) (hw : image y ∈ W)
    (hD : IsClosed D) (hrest : IsClosed (W \ D)) (h0 : image (0 : G.Point k) ∈ D)
    (ha : topologicalKrullDim D ≤ (a : WithBot ℕ∞)) : m ≤ a := by
  have hi := (IsEmbedding.inclusion (component_subset hD hrest h0)).isInducing.topologicalKrullDim_le
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp
    ((hu.component_le hU hy hW hw).trans (hi.trans ha)))

end SectionConjecture
