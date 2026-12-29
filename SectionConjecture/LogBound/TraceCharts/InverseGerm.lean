import SectionConjecture.LogBound.PeriodBoxes.Perturbation

/-!
# Period representatives for a family through zero

Trperiod 981–1013 and trmean 316–323. The ground inverse gives a
jointly continuous family of representatives, holomorphic in the
increments at every nearby parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV Filter Topology Vertical Trace PeriodBoxes
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

/-- Lift a family of ground points through the exponential, using the
same inverse at all nearby parameter values. -/
theorem uniform_period_at_zero {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
    (q : Origin A g) {Y : Type} [TopologicalSpace Y] {y₀ : Y} {I : Type} [Fintype I]
    (p : Y → (I → ℂ) → (model A).pt (base F ℂ))
    (h₀ : ∀ᶠ y in 𝓝 y₀, p y 0 = 0)
    (hp : ∀ᶠ z in 𝓝 (y₀, (0 : I → ℂ)),
      ContinuousAt (fun x : Y × (I → ℂ) => p x.1 x.2) z ∧ HolAt (p z.1) z.2) :
    ∃ l : Y → (I → ℂ) → Space g, (∀ᶠ y in 𝓝 y₀, l y 0 = 0) ∧
      ∀ᶠ z in 𝓝 (y₀, (0 : I → ℂ)),
        ContinuousAt (fun x : Y × (I → ℂ) => l x.1 x.2) z ∧ AnalyticAt ℂ (l z.1) z.2 ∧
          (model A).exp (base F ℂ) (q.lie (l z.1 z.2)) = p z.1 z.2 := by
  have he : ∀ᶠ x in 𝓝 (0 : (model A).pt (base F ℂ)), ∀ i,
      HolAt (fun y : (model A).pt (base F ℂ) => y.val.eval (q.f i)) x := by
    refine eventually_all.mpr fun i => ?_
    exact ((q.regular_zero (K := ℂ) i).holAt_eval.comp (AGp.regAt_val _)).eventually
  have hc : ∀ᶠ x in 𝓝 (0 : (model A).pt (base F ℂ)), ContinuousAt q.coords x :=
    he.mono fun x hx => continuousAt_pi.mpr fun i =>
      (hx i).continuousAt.sub continuousAt_const
  have ht : Tendsto (fun x : Y × (I → ℂ) => p x.1 x.2) (𝓝 (y₀, 0)) (𝓝 0) := by
    simpa only [h₀.self_of_nhds] using hp.self_of_nhds.1.tendsto
  have hκ := q.analytic_κ.eventually_analyticAt
  rw [← q.coords_zero (K := ℂ)] at hκ
  refine ⟨fun y z => q.κ (q.coords (p y z)), h₀.mono fun y hy => by simp [hy], ?_⟩
  filter_upwards [hp, ht.eventually he, ht.eventually hc,
    (hc.self_of_nhds.tendsto.comp ht).eventually hκ, ht.eventually q.ξ_coords]
    with z hz hz' hc' ha hξ
  have hd : AnalyticAt ℂ (fun w => q.coords (p z.1 w)) z.2 := by
    refine AnalyticAt.pi (f := fun i w => q.coords (p z.1 w) i) fun i => ?_
    exact ((hz' i).comp hz.2).analyticAt.sub analyticAt_const
  exact ⟨ha.continuousAt.tendsto.comp (hc'.tendsto.comp hz.1.tendsto),
    ha.comp (f := fun w => q.coords (p z.1 w)) hd, hξ⟩

end SectionConjecture.LogBound.TraceCharts
