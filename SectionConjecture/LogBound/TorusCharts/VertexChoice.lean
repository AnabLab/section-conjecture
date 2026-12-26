import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Separated algebraic vertices at one complex embedding

Trmark 175–186. The positions of the endpoints can be prescribed.
Choose the remaining vertices in specified nonempty complex opens,
keeping them disjoint from one another, the fixed endpoints and a
finite set of punctures.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.VertexChoice

variable {k : Type} {J : Type} [Finite J]

/-- Select the movable vertices without changing any fixed one. -/
theorem select (fixed : J → k) (bad : Set k) (hb : bad.Finite)
    (good : J → Set k) (move : Set J) (hg : ∀ j ∈ move, (good j).Infinite) :
    ∃ v : J → k, (∀ j ∉ move, v j = fixed j) ∧
      (∀ j ∈ move, v j ∈ good j ∧ v j ∉ bad) ∧
      ∀ i ∈ move, ∀ j, i ≠ j → v i ≠ v j := by
  classical
  induction move, Set.toFinite move using Set.Finite.induction_on with
  | empty => exact ⟨fixed, by simp⟩
  | @insert i s hi hs ih =>
    obtain ⟨w, hw, hwg, hsep⟩ := ih fun j hj => hg j (Set.mem_insert_of_mem _ hj)
    obtain ⟨a, ha, hbad⟩ := (hg i (Set.mem_insert i s)).exists_notMem_finite
      (hb.union (Set.finite_range w))
    have hn (j : J) : a ≠ w j := fun h => hbad (.inr ⟨j, h.symm⟩)
    refine ⟨Function.update w i a, ?_, ?_, ?_⟩
    · intro j hj
      rw [Set.mem_insert_iff, not_or] at hj
      rw [Function.update_of_ne hj.1, hw j hj.2]
    · rintro j (rfl|hj)
      · rw [Function.update_self]
        exact ⟨ha, fun h => hbad (.inl h)⟩
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hwg j hj
    · rintro j (rfl|hj) l h
      · rw [Function.update_self, Function.update_of_ne h.symm]
        exact hn l
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        by_cases e : l = i
        · rw [e, Function.update_self]
          exact (hn j).symm
        · rw [Function.update_of_ne e]
          exact hsep j hj l h

variable [Field k] [IsAlgClosed k] [CharZero k] (σ : k →+* ℂ)

/-- The specified embedding contains the rational real and imaginary axes. -/
theorem dense : DenseRange σ := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 2 by decide)
  have he : σ w ^ 2 = Complex.I ^ 2 := by rw [← map_pow, hw, map_neg, map_one, Complex.I_sq]
  obtain ⟨u, hu⟩ : ∃ u : k, σ u = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact ⟨w, h⟩
    · exact ⟨-w, by rw [map_neg, h, neg_neg]⟩
  let f (x : ℝ × ℝ) := (x.1 : ℂ) + x.2 * Complex.I
  have hf : Function.Surjective f := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have h := Rat.denseRange_cast (𝕜 := ℝ)
  have hr := hf.denseRange.comp (h.prodMap h) (by unfold f; fun_prop)
  intro z
  refine closure_mono ?_ (hr z)
  rintro _ ⟨⟨p, q⟩, rfl⟩
  exact ⟨p + q * u, by simp [f, hu]⟩

/-- Infinitely many algebraic choices in each open neighbourhood. -/
theorem infinite {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    (σ ⁻¹' U).Infinite := by
  intro h
  have hsub : U ⊆ σ '' (σ ⁻¹' U) := by
    refine (Dense.open_subset_closure_inter (dense σ) ho).trans
      (closure_minimal ?_ (h.image σ).isClosed)
    rintro _ ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩
  exact infinite_of_mem_nhds hu.some (ho.mem_nhds hu.some_mem) ((h.image σ).subset hsub)

end SectionConjecture.LogBound.TorusCharts.VertexChoice
