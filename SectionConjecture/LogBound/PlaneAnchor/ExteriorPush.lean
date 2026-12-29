import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Data.Set.UnionLift

/-!
# Pushing punctured disks onto their rims

Finitely many disjoint closed patches of a space `T` carry nonzero coordinates, and together with
the part of `T` lying in `K` they cover `T`. Moving each coordinate radially to norm one deforms
`T` into `K` and fixes the points that already lie in `K`. This is step C2.5 of the plan on
issue #2721 (issue #3411).

The homotopy is glued from the identity on the exterior and the radial homotopies on the patches
along a finite closed cover of the product of the unit interval with `T`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set OAI.NumberTheory.Transcendence.Analytic

namespace ExteriorPush

/-- The radial interpolation from a vector (at time `0`) to its normalization (at time `1`). -/
def radial (t : unitInterval) (u : Cn 1) : Cn 1 :=
  (1 - (t : ℝ)) • u + (t : ℝ) • NormedSpace.normalize u

/-- The radial interpolation starts at the given vector. -/
theorem radial_zero (u : Cn 1) : radial 0 u = u := by
  simp [radial]

/-- The radial interpolation ends at the normalized vector. -/
theorem radial_one (u : Cn 1) : radial 1 u = NormedSpace.normalize u := by
  simp [radial]

/-- The radial interpolation is constant on vectors of norm one. -/
theorem radial_of_norm_eq_one (t : unitInterval) {u : Cn 1} (hu : ‖u‖ = 1) :
    radial t u = u := by
  rw [radial, NormedSpace.normalize_eq_self_of_norm_eq_one hu, ← add_smul, sub_add_cancel,
    one_smul]

/-- The radial interpolation of a continuous nowhere zero family is continuous. -/
theorem continuous_radial {X : Type} [TopologicalSpace X] {t : X → unitInterval} {u : X → Cn 1}
    (ht : Continuous t) (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    Continuous fun x => radial (t x) (u x) := by
  have ht' : Continuous fun x => (t x : ℝ) := continuous_subtype_val.comp ht
  have hn : Continuous fun x => ‖u x‖⁻¹ • u x :=
    (hu.norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 x)).smul hu
  exact ((continuous_const.sub ht').smul hu).add (ht'.smul hn)

end ExteriorPush

/-- Radially push finitely many punctured disks onto their rims.
The homotopy takes values in the complete curve and fixes the exterior. -/
theorem exterior_push {J ι : Type} [TopologicalSpace J] [Finite ι] {T K : Set J}
    (closed : IsClosed {x : T | x.val ∈ K})
    (P : ι → Set T) (hp : ∀ i, IsClosed (P i))
    (cover : ∀ x : T, x.val ∈ K ∨ ∃ i, x ∈ P i)
    (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (chart : ι → C(Cn 1, J)) (z : ∀ i, C(P i, Cn 1))
    (nz : ∀ i x, z i x ≠ 0) (inv : ∀ i x, chart i (z i x) = x.val.val)
    (seam : ∀ i (x : P i), x.val.val ∈ K → ‖z i x‖ = 1)
    (rim : ∀ i u, ‖u‖ = 1 → chart i u ∈ K) :
    ∃ r : C(T, K), ContinuousMap.HomotopicRel (ContinuousMap.subtypeVal T)
      ((ContinuousMap.subtypeVal K).comp r) {x : T | x.val ∈ K} := by
  classical
  -- On the exterior the homotopy is constant, on a patch it is radial in the coordinate.
  let F : unitInterval × T → J := fun p =>
    if h : p.2.val ∈ K then p.2.val
    else
      chart ((cover p.2).resolve_left h).choose
        (ExteriorPush.radial p.1 (z _ ⟨p.2, ((cover p.2).resolve_left h).choose_spec⟩))
  have F_ext : ∀ t (x : T), x.val ∈ K → F (t, x) = x.val := fun t x hx => dite_eq_left hx
  have F_patch : ∀ t i (x : P i), F (t, x.val) = chart i (ExteriorPush.radial t (z i x)) := by
    intro t i x
    by_cases hx : x.val.val ∈ K
    · rw [F_ext t _ hx, ExteriorPush.radial_of_norm_eq_one t (seam i x hx), inv]
    · have key : ∀ j (hj : x.val ∈ P j),
          chart j (ExteriorPush.radial t (z j ⟨x.val, hj⟩)) =
            chart i (ExteriorPush.radial t (z i x)) := by
        intro j hj
        obtain rfl : j = i := by
          by_contra hne
          exact Set.disjoint_left.1 (apart j i hne) hj x.2
        rfl
      exact (dite_eq_right hx).trans (key _ _)
  have F_zero : ∀ x : T, F (0, x) = x.val := by
    intro x
    rcases cover x with hx | ⟨i, hi⟩
    · exact F_ext 0 x hx
    · rw [F_patch 0 i ⟨x, hi⟩, ExteriorPush.radial_zero, inv]
  have F_one : ∀ x : T, F (1, x) ∈ K := by
    intro x
    rcases cover x with hx | ⟨i, hi⟩
    · rwa [F_ext 1 x hx]
    · rw [F_patch 1 i ⟨x, hi⟩, ExteriorPush.radial_one]
      exact rim i _ (NormedSpace.norm_normalize_eq_one_iff.2 (nz i _))
  -- Glue along the finite closed cover by the exterior and the patches.
  have F_cont : Continuous F := by
    let S : Option ι → Set (unitInterval × T) := fun o =>
      o.elim {p | p.2.val ∈ K} fun i => {p | p.2 ∈ P i}
    refine (locallyFinite_of_finite S).continuous (Set.eq_univ_of_forall fun p => ?_) ?_ ?_
    · rcases cover p.2 with hx | ⟨i, hi⟩
      · exact Set.mem_iUnion.2 ⟨none, hx⟩
      · exact Set.mem_iUnion.2 ⟨some i, hi⟩
    · rintro (_ | i)
      · exact closed.preimage continuous_snd
      · exact (hp i).preimage continuous_snd
    · rintro (_ | i)
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr
          fun p hx => F_ext p.1 p.2 hx
      · rw [continuousOn_iff_continuous_domRestrict]
        have hz : Continuous fun p : S (some i) => z i ⟨p.val.2, p.2⟩ :=
          (z i).continuous.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2)
        exact ((chart i).continuous.comp (ExteriorPush.continuous_radial
          (continuous_fst.comp continuous_subtype_val) hz fun p => nz i _)).congr
            fun p => (F_patch p.val.1 i ⟨p.val.2, p.2⟩).symm
  exact ⟨⟨fun x => ⟨F (1, x), F_one x⟩,
      (F_cont.comp (Continuous.prodMk_right 1)).subtype_mk F_one⟩,
    ⟨{ toFun := F
       continuous_toFun := F_cont
       map_zero_left := F_zero
       map_one_left := fun _ => rfl
       prop' := fun t x hx => F_ext t x hx }⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
