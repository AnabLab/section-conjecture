import SectionConjecture.LogBound.PlaneAnchor.TreeExterior
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Paths between points of the closed exterior

First lift a path class off the marked points. Then retract the punctured
surface onto the closed exterior by the simultaneous radial projection.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set Topology OAI.NumberTheory.Transcendence Analytic

variable {J : Type} [TopologicalSpace J] [Plots J] [PathConnectedSpace J]
  {S O : Set J}

/-- Removing countably many points from a path-connected complex curve
preserves path connectedness. -/
lemma punctured_pathConnected (dim : PureDim J 1) (hS : S.Countable) :
    PathConnectedSpace ↥(Sᶜ) := by
  have := dim.cManifold
  let f := ContinuousMap.subtypeVal Sᶜ
  have h : (range f)ᶜ.Countable := by
    change (range (Subtype.val : ↥(Sᶜ) → J))ᶜ.Countable
    simpa only [Subtype.range_val, compl_compl] using hS
  obtain ⟨hd, -, hp⟩ := paths_removal (fun x => by rw [(dim x).cdim_eq]; decide)
    f .subtypeVal h
  refine ⟨hd.nonempty, fun x y => ?_⟩
  obtain ⟨⟨p⟩, -⟩ := hp x y (.mk (PathConnectedSpace.somePath (f x) (f y)))
  exact ⟨p⟩

/-- The radial projection is onto because the exterior avoids the marks. -/
lemma exterior_pathConnected [Fintype S] (dim : PureDim J 1)
    (D : ∀ i : S, Disk i) (A : ∀ i, Rim (D i) O) (ho : IsClosed O) (avoid : O ⊆ Sᶜ)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ O ∨ ∃ i, x ∈ (A i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (A i).patch (A j).patch) :
    PathConnectedSpace O := by
  have := punctured_pathConnected dim (Set.toFinite S).countable
  obtain ⟨r, hr⟩ := exterior_map D A ho cover apart
  have onto : Function.Surjective r := fun y =>
    ⟨⟨y.val, avoid y.property⟩, Subtype.ext (hr ⟨y.val, avoid y.property⟩ y.property)⟩
  exact onto.pathConnectedSpace r.continuous

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
