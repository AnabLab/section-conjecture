import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Representing a prescribed path class in the exterior of the disks

Let `J` be a one-dimensional complex manifold, `T ⊆ J` a subset with countable complement and
`K ⊆ T` a subset onto which `T` retracts by a homotopy in `J` relative to `K`. Then every path
of `J` between two points of `K` is homotopic, with fixed endpoints, to a path inside `K`.

First move the path off the countable set `Tᶜ` (`Analytic.paths_removal`), then push it into `K`
along the homotopy, which does not move the endpoints. This is step C2.6 of the plan on issue
#2721; it supplies the return legs between prescribed endpoints on the seams.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set OAI.NumberTheory.Transcendence Analytic

/-- Every path class of a complex curve between two points of a subset with countable
complement is represented by a path inside that subset. -/
private lemma ExteriorPaths.exists_path_avoiding {J : Type} [TopologicalSpace J] [Plots J]
    (dim : PureDim J 1) {T : Set J} (small : Tᶜ.Countable) (x y : T) (p : Path x.val y.val) :
    ∃ s : Path x y, p.Homotopic (s.map continuous_subtype_val) := by
  have := dim.cManifold
  have h : (range (ContinuousMap.subtypeVal T))ᶜ.Countable := by
    change (range (Subtype.val : T → J))ᶜ.Countable
    rwa [Subtype.range_val]
  obtain ⟨⟨s⟩, hs⟩ := (paths_removal (fun z => by rw [(dim z).cdim_eq]; decide)
    (ContinuousMap.subtypeVal T) .subtypeVal h).2.2 x y (.mk p)
  exact ⟨s, (Path.Homotopic.Quotient.exact hs).symm⟩

/-- Prescribe any path class on the complete curve between two exterior
points. A representative in the exterior can avoid all the deleted points. -/
theorem exterior_paths {J : Type} [TopologicalSpace J] [Plots J] (dim : PureDim J 1)
    {T K : Set J} (small : Tᶜ.Countable) (sub : K ⊆ T)
    (r : C(T, K)) (h : ContinuousMap.HomotopicRel (ContinuousMap.subtypeVal T)
      ((ContinuousMap.subtypeVal K).comp r) {x : T | x.val ∈ K})
    (x y : K) (p : Path x.val y.val) :
    ∃ q : Path x y, p.Homotopic (q.map continuous_subtype_val) := by
  obtain ⟨s, hs⟩ := ExteriorPaths.exists_path_avoiding dim small
    ⟨x.val, sub x.property⟩ ⟨y.val, sub y.property⟩ p
  -- The retraction fixes the points of `K`, in particular both endpoints.
  have fixed (z : K) : z = r ⟨z.val, sub z.property⟩ :=
    Subtype.ext (h.fst_eq_snd (x := ⟨z.val, sub z.property⟩) z.property)
  obtain ⟨H⟩ := h
  refine ⟨(s.map r.continuous).cast (fixed x) (fixed y), hs.trans ⟨?_⟩⟩
  exact
    { toFun := fun z => H (z.1, s z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => H.apply_zero (s t)
      map_one_left := fun t => H.apply_one (s t)
      prop' := by
        rintro t u (rfl | rfl)
        · exact H.eq_fst t (by simp)
        · exact H.eq_fst t (by simp) }

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
