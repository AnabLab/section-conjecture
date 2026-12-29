import SectionConjecture.LogBound.PlaneAnchor.BranchAxes
import SectionConjecture.LogBound.PlaneAnchor.ComponentExterior
import SectionConjecture.LogBound.PlaneAnchor.RadiusArcs

/-!
# Component loops and return legs at one radius

For trperiod, Lemma `lem:gen`, C2.12–16. Choose the loop representatives
away from the punctures and the points at infinity. The same positive
radius then works for all their images and for the ends of all returns.
Reindexing the integral basis need not move any path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.ComponentBasis

open Filter Topology Set Metric
open OAI.NumberTheory.Transcendence Analytic

variable {B D : Type} [DecidableEq B] [TopologicalSpace D] {V S F : Set D}

/-- Use the identification from the rank of the smoothing on the rows
as well as on the dual basis, including when the component rank is zero. -/
def reindex {T : Type} [DecidableEq T] (A : ComponentBasis B V) (l : B ≃ T) :
    ComponentBasis T V where
  α := A.α.reindex l
  x := A.x
  hx := A.hx
  q i := A.q (l.symm i)
  avoids i := A.avoids (l.symm i)
  read i j := by
    simp only [Module.Basis.reindex_apply, ← A.read, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]

/-- With these cuts, deleting the open disks leaves the base point
and every component loop untouched. All paths use the same parameters. -/
theorem branch_radius [Plots D] [T2Space D] [PathConnectedSpace D] [Finite S] [Finite B]
    (A : ComponentBasis B (S ∪ F)) (b : ∀ i : S, BranchParam i.val)
    (dim : PureDim D 1) (hf : F.Finite) (disj : Disjoint S F) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let V := (⋃ i : S, (b i).map '' ball (0 : ℂ) r)ᶜ
      Nonempty (RadiusArcs (fun i => (b i).map) F r) ∧ V ⊆ Sᶜ ∧
        A.x ∈ V ∧ ∀ i t, A.q i t ∈ V := by
  obtain ⟨R, hR, keep⟩ := A.small_exteriors (fun i => (b i).map)
    (fun i => (b i).iso.holAt.continuousAt) (fun i => by
      rw [(b i).center]
      exact Or.inl i.property)
  have arcs := radius_arcs (b := fun i => (b i).map) dim
    (fun i => (b i).center) (fun i => (b i).iso) hf disj
  filter_upwards [arcs, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r ha hr small
  refine ⟨ha, fun x hx h => hx (mem_iUnion.mpr ⟨⟨x, h⟩, 0, mem_ball_self hr,
    (b ⟨x, h⟩).center⟩), keep _ ?_⟩
  intro x hx
  rw [mem_compl_iff, not_not] at hx
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
  exact ⟨i, t, (mem_ball_zero_iff.mp ht).le.trans small.le, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.ComponentBasis
