import SectionConjecture.LogBound.TraceCharts.CommonMargin
import SectionConjecture.LogBound.TraceCharts.PoweredRadius
import SectionConjecture.LogBound.TraceCharts.SlotRay

/-!
# The prescribed common path on the full disk

Trperiod 981–1013 and trmean 316–323. Select the depth threshold
before the angles and the winding numbers. The path realizes the
actual displacement from the common tape at the endpoint.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV Filter Topology Metric Trace TraceRows PeriodBoxes
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize
open scoped Classical

variable {g : ℕ} {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F}
  (r : Region g) (q : Origin A g)

/-- At every accepted representative the same full disk works for
all phase points. The endpoint contribution uses the actual powers. -/
theorem common_tape_path :
    ∃ L₀ K : ℝ, ∀ {I J : Type} [Fintype J] {d : Axes J} (E : IntermediateField ℚ qbar)
      (e : J → ℕ+) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
      (j : I ≃ Fin g) (S : J → ℝ), (∀ i, K ≤ S (δ i)) →
      ∃ ρ > 1, ∀ L ≥ L₀, ∀ a ∈ r.D, ∀ τ : qbar →+* ℂ, ∀ θ : J → Circle,
        let x := tint e S θ
        let Δ := fun (z : ℂ) (i : Fin g) => eval τ (z • x) ((Axes.common E e δ hd).val (j.symm i))
        let path := fun z => a + q.κ (Δ z)
        DifferentiableOn ℂ path (ball 0 ρ) ∧ Set.MapsTo path (ball 0 ρ) (r.domain L) ∧
          path 0 = a ∧ path 1 = a + q.κ (fun i => x (δ (j.symm i)) ^ (e (δ (j.symm i)) : ℕ)) := by
  obtain ⟨L₀, ε, hε, h⟩ := common_period_margin r q 0
  obtain ⟨K, hK⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε)).exists
  refine ⟨L₀, K, ?_⟩
  intro I J _ d E e δ hd j S hS
  obtain ⟨ρ, hρ, h'⟩ := h (e ∘ δ ∘ j.symm)
  refine ⟨ρ, hρ, ?_⟩
  intro L hL a ha τ θ x Δ path
  let y : Space g := fun i => x (δ (j.symm i)) ^ (e (δ (j.symm i)) : ℕ)
  have hy : ‖y‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro i
    let t := δ (j.symm i)
    change ‖tint e S θ t ^ (e t : ℕ)‖ ≤ ε
    rw [norm_pow, norm_tint, rad, ← Real.exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (by exact_mod_cast (e t).pos.ne')]
    exact (Real.exp_le_exp.mpr (neg_le_neg (hS _))).trans (le_of_lt hK)
  have hΔ : Δ = fun (z : ℂ) i => z ^ (e (δ (j.symm i)) : ℕ) * y i := by
    funext z i
    exact power_ray τ x e z (δ (j.symm i))
  unfold path
  rw [hΔ]
  exact h' L hL a (.inl ha) y hy

end SectionConjecture.LogBound.TraceCharts
