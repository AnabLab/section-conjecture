import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Closed patches around disjoint rims

Recover closed patches and continuous nonzero coordinates on the punctured surface.
This is C2.5 of the plane-anchor plan on issue #2721, as specified in issue #3410.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set Metric OAI.NumberTheory.Transcendence.Analytic

/-- Cut out the open disks, retaining every rim. On the punctured
surface, possibly with additional points removed, recover the closed
patches and the nonzero coordinate on each of them. -/
theorem exterior_rims {J ι : Type} [TopologicalSpace J] [T2Space J] {T K : Set J}
    (chart : ι → C(Cn 1, J))
    (inj : ∀ i, InjOn (chart i) (closedBall 0 1))
    (op : ∀ i, IsOpen (chart i '' ball 0 1))
    (disj : ∀ i j, i ≠ j →
      Disjoint (chart i '' closedBall 0 1) (chart j '' closedBall 0 1))
    (deleted : ∀ i, chart i 0 ∉ T)
    (keep : ∀ i z, ‖z‖ = 1 → chart i z ∈ T)
    (cut : K = T \ ⋃ i, chart i '' ball 0 1) :
    IsClosed {x : T | x.val ∈ K} ∧ (∀ i u, ‖u‖ = 1 → chart i u ∈ K) ∧
    ∃ (P : ι → Set T) (z : ∀ i, C(P i, Cn 1)),
      (∀ i, IsClosed (P i)) ∧ (∀ x : T, x.val ∈ K ∨ ∃ i, x ∈ P i) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i x, z i x ≠ 0) ∧ (∀ i x, chart i (z i x) = x.val.val) ∧
      (∀ i (x : P i), x.val.val ∈ K → ‖z i x‖ = 1) := by
  classical
  let D : Set (Cn 1) := closedBall 0 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let e (i : ι) : D ≃ chart i '' D := Equiv.Set.imageOfInjOn (chart i) D (inj i)
  have he (i : ι) : Continuous (e i) :=
    ((chart i).continuous.comp continuous_subtype_val).subtype_mk _
  let h (i : ι) : D ≃ₜ chart i '' D :=
    (e i).toHomeomorphOfContinuousClosed (he i) (he i).isClosedMap
  let P (i : ι) : Set T := {x | x.val ∈ chart i '' D}
  let q (i : ι) : C(P i, chart i '' D) :=
    ⟨fun x ↦ ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let z (i : ι) : C(P i, Cn 1) :=
    ⟨fun x ↦ (h i).symm (q i x),
      continuous_subtype_val.comp ((h i).symm.continuous.comp (q i).continuous)⟩
  have hz (i : ι) (x : P i) : chart i (z i x) = x.val.val :=
    congrArg Subtype.val ((h i).apply_symm_apply (q i x))
  have hzD (i : ι) (x : P i) : z i x ∈ D := ((h i).symm (q i x)).property
  refine ⟨?_, ?_, P, z, ?_, ?_, ?_, ?_, hz, ?_⟩
  · have hopen : IsOpen (⋃ i, chart i '' ball 0 1) := isOpen_iUnion op
    have hK : {x : T | x.val ∈ K} =
        (Subtype.val ⁻¹' (⋃ i, chart i '' ball 0 1))ᶜ := by
      ext x
      simp [cut]
    rw [hK]
    exact (hopen.preimage continuous_subtype_val).isClosed_compl
  · intro i u hu
    rw [cut]
    refine ⟨keep i u hu, ?_⟩
    intro huU
    obtain ⟨j, v, hv, hvu⟩ := mem_iUnion.mp huU
    have huD : u ∈ D := by simp [D, hu]
    have hvD : v ∈ D := ball_subset_closedBall hv
    by_cases hji : j = i
    · subst j
      have hvu' : v = u := inj i hvD huD hvu
      have hlt : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
      rw [hvu', hu] at hlt
      exact (lt_irrefl (1 : ℝ)) hlt
    · exact Set.disjoint_left.mp (disj j i hji) ⟨v, hvD, hvu⟩ ⟨u, huD, rfl⟩
  · intro i
    exact (hD.image (chart i).continuous).isClosed.preimage continuous_subtype_val
  · intro x
    by_cases hx : x.val ∈ K
    · exact Or.inl hx
    · right
      have hxU : x.val ∈ ⋃ i, chart i '' ball 0 1 := by
        by_contra hxU
        exact hx (by rw [cut]; exact ⟨x.property, hxU⟩)
      obtain ⟨i, u, hu, hux⟩ := mem_iUnion.mp hxU
      exact ⟨i, u, ball_subset_closedBall hu, hux⟩
  · intro i j hij
    exact (disj i j hij).preimage Subtype.val
  · intro i x hx
    apply deleted i
    have hxz := hz i x
    rw [hx] at hxz
    exact hxz.symm ▸ x.val.property
  · intro i x hxK
    apply le_antisymm (mem_closedBall_zero_iff.mp (hzD i x))
    by_contra hle
    have hlt : ‖z i x‖ < 1 := lt_of_not_ge hle
    have hxU : x.val.val ∈ ⋃ j, chart j '' ball 0 1 :=
      mem_iUnion.mpr ⟨i, z i x, mem_ball_zero_iff.mpr hlt, hz i x⟩
    exact ((cut ▸ hxK).2) hxU

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
