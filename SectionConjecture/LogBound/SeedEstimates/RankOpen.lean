import SectionConjecture.LogBound.SeedEstimates.PlanColumns
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# One open with constant dimensions on the whole central flag

Preserve a single nonzero coefficient of a maximal minor at the
generic point. Larger minors vanish identically. Take the product
over the finitely many steps, including the tests selecting columns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open PowerSeries
open scoped LaurentSeries

variable {R n m K : Type} [CommRing R] [Fintype n] [Fintype m] [Field K]

private theorem spec_minor (A : Matrix n m R⟦X⟧) {k : ℕ} (f : Fin k → n) (g : Fin k → m)
    (π : R →+* K) : ((spec π A).submatrix f g).det =
      algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.map π (minor A f g)) := by
  let σ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map π)
  change _ = σ (A.submatrix f g).det
  rw [RingHom.map_det]
  rfl

private theorem rank_spec_open (A : Matrix n m R⟦X⟧) (π : R →+* K)
    (hπ : Function.Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L),
      φ e ≠ 0 → (spec φ A).rank = (spec π A).rank := by
  classical
  let k := (spec π A).rank
  obtain ⟨f,g,hfg⟩ := (Matrix.le_rank_iff_minor (spec π A) k).mp le_rfl
  obtain ⟨t, ht⟩ : ∃ t, π (coeff t (minor A f g)) ≠ 0 := by
    by_contra! hall
    have hz : PowerSeries.map π (minor A f g) = 0 := by
      ext j
      rw [coeff_map, hall, map_zero]
    exact hfg (by rw [spec_minor, hz, map_zero])
  refine ⟨_, ht, fun {L} _ φ hφ => le_antisymm ?_ ?_⟩
  · obtain ⟨a,b,hab⟩ := (Matrix.le_rank_iff_minor (spec φ A) (spec φ A).rank).mp le_rfl
    apply (Matrix.le_rank_iff_minor (spec π A) _).mpr
    refine ⟨a,b,fun e => hab ?_⟩
    rw [spec_minor] at e ⊢
    have hinj : Function.Injective (algebraMap K⟦X⟧ K⸨X⸩) := HahnSeries.ofPowerSeries_injective
    have h0 : PowerSeries.map π (minor A a b) = 0 := by
      apply hinj
      rw [e, map_zero]
    have hz : minor A a b = 0 := by
      apply PowerSeries.map_injective π hπ
      rw [h0, map_zero]
    rw [hz, map_zero, map_zero]
  · apply (Matrix.le_rank_iff_minor (spec φ A) k).mpr
    refine ⟨f,g,fun e => hφ ?_⟩
    rw [spec_minor] at e
    have hinj : Function.Injective (algebraMap L⟦X⟧ L⸨X⸩) := HahnSeries.ofPowerSeries_injective
    have hz : PowerSeries.map φ (minor A f g) = 0 := by
      apply hinj
      rw [e, map_zero]
    rw [← coeff_map, hz, map_zero]

theorem HasColumns.rank_open {F : FlagFamily R n} {j : ℤ} (h : HasColumns F j)
    (π : R →+* K) (hπ : Function.Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L), φ e ≠ 0 →
      Module.finrank L⸨X⸩ (F L φ j) = Module.finrank K⸨X⸩ (F K π j) := by
  classical
  obtain ⟨r, ι, _, _, A, S, hS, cols⟩ := h
  obtain ⟨a, ha⟩ := cols π
  obtain ⟨e, he, rank⟩ := rank_spec_open (A a) π hπ
  let T := hS.toFinset.filter (· ≠ 0)
  refine ⟨e * ∏ u ∈ T, u, ?_, fun {L} _ φ hφ => ?_⟩
  · rw [map_mul, map_prod]
    exact mul_ne_zero he (Finset.prod_ne_zero_iff.mpr fun u hu =>
      (map_ne_zero_iff π hπ).mpr (Finset.mem_filter.mp hu).2)
  · rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hφ
    have same (u : R) (hu : u ∈ S) : φ u = 0 ↔ π u = 0 := by
      by_cases h0 : u = 0
      · simp [h0]
      · exact iff_of_false (hφ.2 u (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hu, h0⟩))
          ((map_ne_zero_iff π hπ).mpr h0)
    rw [ha φ same, ha π fun _ _ => Iff.rfl]
    exact rank φ hφ.1

theorem FiniteSteps.rank_open {F : FlagFamily R n} (steps : FiniteSteps F)
    (cols : ∀ j, HasColumns F j) (π : R →+* K) (hπ : Function.Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L), φ e ≠ 0 → ∀ j,
      Module.finrank L⸨X⸩ (F L φ j) = Module.finrank K⸨X⸩ (F K π j) := by
  classical
  obtain ⟨S, hS, reps⟩ := steps.representatives
  choose e he rank using fun j => (cols j).rank_open π hπ
  refine ⟨∏ j ∈ hS.toFinset, e j, ?_, fun {L} _ φ hφ j => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => he j
  · rw [map_prod, Finset.prod_ne_zero_iff] at hφ
    obtain ⟨i, hi, eq⟩ := reps j
    rw [← eq φ, ← eq π]
    exact rank i φ (hφ i (hS.mem_toFinset.mpr hi))

end SectionConjecture.LogBound.SeedCategory.Pivot

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport SeedCategory.Pivot
open scoped LaurentSeries

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

theorem CentralPlan.evaluate_rank_open (p : CentralPlan ok D X F s)
    (h : ∀ u ∈ s.plan.inputs, u.seed.OnChart) :
    ∃ e : D.1.A, D.1.val e ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : D.1.A →+* L),
      φ e ≠ 0 → ∀ j, Module.finrank L (p.evaluate φ j) = Module.finrank K (F j) := by
  obtain ⟨steps, cols⟩ := p.columns h
  obtain ⟨e, he, rank⟩ := steps.rank_open cols D.1.val D.1.inj
  refine ⟨e, he, fun {L} _ φ hφ j => ?_⟩
  have eq := rank φ hφ j
  have left := finrank_vecSpan (algebraMap L L⸨X⸩) (p.evaluate φ j)
  have right := finrank_vecSpan (algebraMap (↥K) (↥K)⸨X⸩) (p.evaluate D.1.val j)
  exact left.symm.trans (eq.trans (right.trans
    (congrArg (fun V : ModuleFlag K I => Module.finrank K (V j)) p.generic)))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
