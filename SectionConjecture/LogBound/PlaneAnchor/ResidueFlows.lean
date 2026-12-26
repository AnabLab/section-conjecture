import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Balancing residues by flows on a finite graph

This file proves the finite incidence step C2.3 of the plan on issue #2721:
prescribed pole residues of total zero can be balanced by opposite node residues.
See issue #3107 and part 1 of "Adjoints on the normalization" on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

namespace ResidueFlows

variable {V E K : Type*} [Fintype E] [DecidableEq V] [AddCommGroup K]

/-- The divergence of an edge flow, with positive contributions at destinations. -/
def divergence (src dst : E → V) : (E → K) →+ (V → K) where
  toFun u v := ∑ e, ((if dst e = v then u e else 0) - (if src e = v then u e else 0))
  map_zero' := by
    ext v
    simp
  map_add' u w := by
    ext v
    simp only [Pi.add_apply, ite_add_zero, add_sub_add_comm, Finset.sum_add_distrib]

/-- A flow supported on one edge has divergence at its two endpoints only. -/
theorem divergence_single [DecidableEq E] (src dst : E → V) (e : E) (c : K) (v : V) :
    divergence src dst (fun f ↦ if f = e then c else 0) v =
      (if dst e = v then c else 0) - (if src e = v then c else 0) := by
  classical
  change (∑ f, ((if dst f = v then (if f = e then c else 0) else 0) -
    (if src f = v then (if f = e then c else 0) else 0))) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    simp [hfe]
  · intro he
    simp at he

/-- A path carries any coefficient between its endpoints, with intermediate terms cancelling. -/
theorem path_flow (src dst : E → V) {i j : V}
    (h : Relation.ReflTransGen
      (fun v w ↦ ∃ e, src e = v ∧ dst e = w ∨ dst e = v ∧ src e = w) i j)
    (c : K) :
    ∃ u : E → K, divergence src dst u =
      fun v ↦ (if j = v then c else 0) - (if i = v then c else 0) := by
  classical
  induction h with
  | refl =>
    refine ⟨0, ?_⟩
    ext v
    simp
  | @tail j k _ hstep ih =>
    obtain ⟨u, hu⟩ := ih
    have hs : ∃ w : E → K, divergence src dst w =
        fun v ↦ (if k = v then c else 0) - (if j = v then c else 0) := by
      obtain ⟨e, he | he⟩ := hstep
      · refine ⟨fun f ↦ if f = e then c else 0, ?_⟩
        ext v
        rw [divergence_single, he.1, he.2]
      · refine ⟨-(fun f ↦ if f = e then c else 0), ?_⟩
        rw [map_neg]
        ext v
        simp only [Pi.neg_apply, divergence_single, he.1, he.2, neg_sub]
    obtain ⟨w, hw⟩ := hs
    refine ⟨u + w, ?_⟩
    rw [map_add, hu, hw]
    ext v
    simp only [Pi.add_apply]
    rw [add_comm, sub_add_sub_cancel]

end ResidueFlows

/-- Given the residue at each auxiliary pole and the vertex of each pole,
choose opposite branch residues with the required vertex balance.
Connectedness is supplied as finite directed paths allowing either sign. -/
theorem balance {V E A : Type} [Fintype V] [Fintype E] [Fintype A] [DecidableEq V]
    (src dst : E → V) (atPole : A → V)
    (conn : ∀ i j, Relation.ReflTransGen
      (fun v w => ∃ e, src e = v ∧ dst e = w ∨ dst e = v ∧ src e = w) i j)
    {K : Type} [Field K] (r : A → K) (hr : ∑ i, r i = 0) :
    ∃ u : E → K, ∀ v,
      (∑ i, if atPole i = v then r i else 0) +
      (∑ e, ((if dst e = v then u e else 0) - (if src e = v then u e else 0))) = 0 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨0, fun v ↦ isEmptyElim v⟩
  | inr h =>
    let root : V := Classical.choice h
    choose u hu using fun a ↦ ResidueFlows.path_flow src dst (conn (atPole a) root) (r a)
    refine ⟨∑ a, u a, ?_⟩
    intro v
    change (∑ a, if atPole a = v then r a else 0) +
      ResidueFlows.divergence src dst (∑ a, u a) v = 0
    simp only [map_sum, Finset.sum_apply, hu]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_irrel, hr]
    simp

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
