import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The sign of a permutation and its number of orbits

The sign of a permutation of a finite set with `n` elements and `k` orbits is `(-1) ^ (n + k)`
(`sign_eq_of_orbits`).
-/

namespace SectionConjecture.Standard.GeometricPi1

open Equiv.Perm

theorem card_image_eq {D W W' : Type*} [DecidableEq W] [DecidableEq W'] (S : Finset D) (v : D → W)
    (w : D → W') (h : ∀ x ∈ S, ∀ y ∈ S, v x = v y ↔ w x = w y) :
    (S.image v).card = (S.image w).card := by
  classical
  have h1 : ((S.image fun x ↦ (v x, w x)).image Prod.fst).card =
      (S.image fun x ↦ (v x, w x)).card := by
    refine Finset.card_image_of_injOn ?_
    simp only [Set.InjOn, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact Prod.ext hxy ((h x hx y hy).mp hxy)
  have h2 : ((S.image fun x ↦ (v x, w x)).image Prod.snd).card =
      (S.image fun x ↦ (v x, w x)).card := by
    refine Finset.card_image_of_injOn ?_
    simp only [Set.InjOn, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact Prod.ext ((h x hx y hy).mpr hxy) hxy
  rw [Finset.image_image] at h1 h2
  exact h1.trans h2.symm

/-- The sign of a permutation in terms of the numbers of elements and orbits. -/
theorem sign_eq_of_orbits {D W : Type*} [Fintype D] [DecidableEq D] [Fintype W] (σ : Equiv.Perm D)
    (v : D → W) (hv : Function.Surjective v) (h : ∀ x y, v x = v y ↔ σ.SameCycle x y) :
    sign σ = (-1) ^ (Fintype.card D + Fintype.card W) := by
  classical
  have h1 : (σ.support.image v).card = σ.cycleFactorsFinset.card := by
    rw [card_image_eq σ.support v σ.cycleOf fun x hx y hy ↦ ?_]
    · congr 1
      ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact cycleOf_mem_cycleFactorsFinset_iff.mpr hx
      · intro hc
        obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
        exact ⟨x, mem_cycleFactorsFinset_support_le hc hx, (cycle_is_cycleOf hx hc).symm⟩
    · rw [h]
      refine ⟨fun hxy ↦ hxy.cycleOf_eq, fun hxy ↦ ?_⟩
      exact (mem_support_cycleOf_iff.mp (hxy ▸ mem_support_cycleOf_iff.mpr ⟨.refl σ y, hy⟩)).1
  have h2 : (σ.supportᶜ.image v).card = σ.supportᶜ.card := by
    refine Finset.card_image_of_injOn fun x hx y _ hxy ↦ ?_
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, mem_support, not_not] at hx
    exact ((h x y).mp hxy).eq_of_left hx
  have h3 : Fintype.card W = (σ.support.image v).card + (σ.supportᶜ.image v).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.image_union, Finset.union_compl,
      Finset.image_univ_of_surjective hv, Finset.card_univ]
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    simp only [Finset.mem_compl, mem_support, not_not] at hy
    rw [← ((h y x).mp hxy).eq_of_left hy, mem_support] at hx
    exact hx hy
  have h4 := σ.support.card_add_card_compl
  rw [sign_of_cycleType, sum_cycleType, h3, h1, h2, ← h4]
  have h5 : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := by simp [cycleType_def]
  rw [h5, show σ.support.card + σ.supportᶜ.card + (σ.cycleFactorsFinset.card + σ.supportᶜ.card) =
    σ.support.card + σ.cycleFactorsFinset.card + 2 * σ.supportᶜ.card by ring, pow_add _ _ (2 * _),
    pow_mul]
  simp

end SectionConjecture.Standard.GeometricPi1
