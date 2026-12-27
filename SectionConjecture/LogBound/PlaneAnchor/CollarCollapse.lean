import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact

/-!
# Pinching the middle circles of the closed collars

C2 step 5 of the plan on issue #2721 (issue #3343). A smooth fibre `Y` and a singular fibre `X`
are covered by one compact exterior `O` and by closed cylinders, one for each node. The two covers
have the same overlaps, and on the cylinders the map to `X` only crushes the circle at height `t`
over each node. We construct the resulting map `Y → X` and show that it is an isomorphism away from
the nodes, in the sense of `Excises`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence
open scoped unitInterval

variable {E : Type} [TopologicalSpace E]

/-- The circle over each node at the chosen interior radius. -/
def middle (t : I) : C(E × Circle, E × I × Circle) :=
  ⟨fun p => (p.1, t, p.2), by fun_prop⟩

namespace CollarCollapse

/-- If a compact space `O` and a compact space `N` jointly cover a Hausdorff space `Y`, then maps
from `O` and `N` to `X` that agree on all identifications made in `Y` descend to a continuous map
`Y → X`. -/
theorem exists_desc {O N X Y : Type*} [TopologicalSpace O] [CompactSpace O]
    [TopologicalSpace N] [CompactSpace N] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (old : C(O, X)) (near : C(O, Y)) (cone : C(N, X)) (neck : C(N, Y))
    (ha : Function.Injective near) (hn : Function.Injective neck)
    (seam : ∀ a r, near a = neck r → old a = cone r)
    (hy : ∀ y, y ∈ Set.range near ∨ y ∈ Set.range neck) :
    ∃ f : C(Y, X), (∀ a, f (near a) = old a) ∧ ∀ r, f (neck r) = cone r := by
  let p : C(O ⊕ N, Y) := ⟨Sum.elim near neck, near.continuous.sumElim neck.continuous⟩
  let q : C(O ⊕ N, X) := ⟨Sum.elim old cone, old.continuous.sumElim cone.continuous⟩
  have hp : Function.Surjective p := fun y => by
    rcases hy y with ⟨a, h⟩ | ⟨r, h⟩
    exacts [⟨.inl a, h⟩, ⟨.inr r, h⟩]
  have hq : Topology.IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hp
  have hpq : Function.FactorsThrough q p := by
    rintro (a | r) (b | s) h
    · exact congrArg old (ha h)
    · exact seam a s h
    · exact (seam b r h.symm).symm
    · exact congrArg cone (hn h)
  have hl (x : O ⊕ N) : hq.lift q hpq (p x) = q x :=
    DFunLike.congr_fun (hq.lift_comp q hpq) x
  exact ⟨hq.lift q hpq, fun a => hl (.inl a), fun r => hl (.inr r)⟩

end CollarCollapse

/-- O is one exterior for both fibres. The two neck maps use the same
closed cylinder. The central one parametrizes two discs meeting at their
centres and the smooth one parametrizes the closed annulus. -/
theorem collapse_of_collars [Finite E] [DiscreteTopology E]
    {O X Y : Type} [TopologicalSpace O] [CompactSpace O]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (old : C(O, X)) (near : C(O, Y))
    (cone : C(E × I × Circle, X)) (neck : C(E × I × Circle, Y))
    (node : C(E, X)) (t : I) (ht : 0 < t) (ht' : t < 1)
    (hi : Function.Injective node)
    (ho : Function.Injective old) (ha : Function.Injective near)
    (hn : Function.Injective neck)
    (hmid : ∀ e z, cone (e, t, z) = node e)
    (hf : ∀ r s, cone r = cone s →
      r = s ∨ (r.1 = s.1 ∧ r.2.1 = t ∧ s.2.1 = t))
    (seam : ∀ a r, near a = neck r ↔ old a = cone r)
    (hx : ∀ x, x ∈ Set.range old ∨ x ∈ Set.range cone)
    (hy : ∀ y, y ∈ Set.range near ∨ y ∈ Set.range neck) :
    ∃ f : C(Y, X), (∀ a, f (near a) = old a) ∧ (∀ r, f (neck r) = cone r) ∧
      Excises Prod.fst (neck.comp (middle t)) node f := by
  obtain ⟨f, hfo, hfc⟩ := CollarCollapse.exists_desc old near cone neck ha hn
    (fun a r => (seam a r).1) hy
  refine ⟨f, hfo, hfc, ?_, hi, ?_, ?_, ?_⟩
  · -- the square commutes
    rintro ⟨e, z⟩
    exact ((hfc _).trans (hmid e z)).symm
  · -- the middle circles are embedded in `Y`
    rintro ⟨e, z⟩ ⟨e', z'⟩ h
    have h' : (e, t, z) = (e', t, z') := hn h
    simp only [Prod.mk.injEq, true_and] at h' ⊢
    exact h'
  · -- the inverse image of a node is its middle circle
    intro e y h
    rcases hy y with ⟨a, rfl⟩ | ⟨⟨e', s, z⟩, rfl⟩
    · rw [hfo, ← hmid e 1] at h
      exact ⟨(e, 1), rfl, ((seam a _).2 h.symm).symm⟩
    · rw [hfc, ← hmid e 1] at h
      rcases hf _ _ h with h | ⟨h, -, h'⟩
      · exact ⟨(e, 1), rfl, congrArg neck h⟩
      · obtain rfl : e = e' := h
        obtain rfl : s = t := h'
        exact ⟨(e, z), rfl, rfl⟩
  · -- a point that is not a node has exactly one preimage
    intro x hxn
    rcases hx x with ⟨a, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨near a, hfo a, fun y h => ?_⟩
      rcases hy y with ⟨b, rfl⟩ | ⟨s, rfl⟩
      · exact congrArg near (ho ((hfo b).symm.trans h))
      · exact ((seam a s).2 (h.symm.trans (hfc s))).symm
    · refine ⟨neck r, hfc r, fun y h => ?_⟩
      rcases hy y with ⟨b, rfl⟩ | ⟨s, rfl⟩
      · exact (seam b r).2 ((hfo b).symm.trans h)
      · rcases hf s r ((hfc s).symm.trans h) with h | ⟨-, -, h⟩
        · exact congrArg neck h
        · refine (hxn ⟨r.1, ?_⟩).elim
          rw [← hmid r.1 r.2.2, ← h]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
