import SectionConjecture.LogBound.TraceCharts.WindowBounds

/-!
# Uniform frame weights over the complex embeddings

Trmark 465–475. At fixed level each algebraic coefficient has
finitely many conjugates. Sum their individual bounds over each
frame before choosing the embedding of the observation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds

private theorem coefficient_norm_bound (x : qbar) :
    ∃ B : ℝ, ∀ τ : qbar →+* ℂ, ‖τ x‖ ≤ B := by
  obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  obtain ⟨B, hB⟩ := ((p.aroots ℂ).toFinset.finite_toSet.image norm).bddAbove
  refine ⟨B, fun τ => hB ⟨τ x, Multiset.mem_toFinset.mpr ?_, rfl⟩⟩
  refine Polynomial.mem_aroots.mpr ⟨hp, ?_⟩
  rw [show τ x = τ.toRatAlgHom x from rfl, Polynomial.aeval_algHom_apply, hx, map_zero]

/-- One weight controls both directions of the frame at every complex embedding. -/
theorem uniform_frameWeight {A G : Type} [CommRing A] [Group G] [Fintype G]
    {D : PuncturedLineData A} {F : Torsor D.B G} (fr : Jet.Kit D F) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ τ : qbar →+* ℂ,
      max (frameWeight D F τ fr.F) (frameWeight D F τ fr.F') ≤ W := by
  choose b hb using coefficient_norm_bound
  let weight {I : Type} [Fintype I] (E : I → G → List (qbar × F)) :=
    ∑ i, ∑ g, ((E i g).map fun c => b c.1).sum
  have h {I : Type} [Fintype I] (E : I → G → List (qbar × F)) (τ : qbar →+* ℂ) :
      frameWeight D F τ E ≤ weight E :=
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      List.sum_le_sum fun c _ => hb c.1 τ
  exact ⟨max 0 (max (weight fr.F) (weight fr.F')), le_max_left _ _, fun τ =>
    le_max_of_le_right (max_le_max (h fr.F τ) (h fr.F' τ))⟩

end SectionConjecture.LogBound.TraceCharts
