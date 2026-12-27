import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Separation.Regular

/-!
# Joint limits along the bottom edge of a strip

This file proves C2 step 14 of the plan on issue #2721, as stated in issue #3478:
joint limits from positive heights vary continuously along the bottom edge, and inserting
those limits gives continuity at every bottom point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Filter Set Topology
open scoped unitInterval

/-- Local regular factors give a continuous limit in a single transported
frame on the face, independently of how the charts were chosen. The
approach to the face allows both coordinates to move. -/
theorem strip_limits {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    (f : I × I → Y) (u : I → Y)
    (h : ∀ i, Tendsto f (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (u i))) :
    Continuous u ∧ ∀ i, ContinuousAt
      (fun p : I × I => if p.2 = 0 then u p.1 else f p) (i, 0) := by
  classical
  let A : Set (I × I) := univ ×ˢ Ioi 0
  let B : Set (I × I) := {p | p.2 = 0}
  have hclosure (i : I) : (i, (0 : I)) ∈ closure A := by
    dsimp [A]
    rw [closure_prod_eq, closure_univ, closure_Ioi' ⟨1, zero_lt_one⟩]
    simp
  have hB : B ⊆ closure A := by
    rintro ⟨i, t⟩ (ht : t = 0)
    subst t
    exact hclosure i
  have hE : ContinuousOn (extendFrom A f) B := by
    apply continuousOn_extendFrom hB
    rintro ⟨i, t⟩ (ht : t = 0)
    subst t
    exact ⟨u i, h i⟩
  have heq (i : I) : extendFrom A f (i, 0) = u i :=
    extendFrom_eq (hclosure i) (h i)
  have hu : Continuous u := by
    have hc := hE.comp_continuous (continuous_id.prodMk continuous_const)
      (fun i : I ↦ show (i, (0 : I)) ∈ B from rfl)
    simpa only [Function.comp_def, id_eq, heq] using hc
  refine ⟨hu, fun i ↦ ?_⟩
  let g : I × I → Y := fun p ↦ if p.2 = 0 then u p.1 else f p
  have hg (j : I) : g (j, 0) = u j := by simp [g]
  have hbottom : ContinuousWithinAt g B (i, 0) := by
    apply (hu.comp continuous_fst).continuousAt.continuousWithinAt.congr
    · intro p hp
      simp [g, show p.2 = 0 from hp]
    · exact hg i
  have hpos : ContinuousWithinAt g A (i, 0) := by
    change Tendsto g (𝓝[A] (i, (0 : I))) (𝓝 (g (i, 0)))
    rw [hg]
    apply (h i).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp' : p.2 ≠ 0 := ne_of_gt hp.2
    simp [g, hp']
  have hcover : B ∪ A = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p.2 = 0
    · exact Or.inl hp
    · exact Or.inr ⟨mem_univ _, lt_of_le_of_ne bot_le (Ne.symm hp)⟩
  have hc := hbottom.union hpos
  rw [hcover, continuousWithinAt_univ] at hc
  exact hc

end SectionConjecture.LogBound.PlaneAnchor.Transport
