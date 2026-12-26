import SectionConjecture.LogBound.TorusLevels.PreparedPlan

/-!
# One trace bound and one start for both readings

Trrank 169–174 fixes the positive perturbation depth coefficient.
Trmark 437–479 takes the small positive coefficient on the larger
open. For trmean 315–324 use these coefficients throughout the
catalogue and cover the cost of every fibre by a single bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCatalogue.TraceBounds

variable {g : ℕ} (R : TraceRows.Region g) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)

/-- Use the same region and depths for both readings and pay for a uniform
upper bound on the format parameter of the slices. -/
noncomputable def ofControl (Emax : ℝ) : TraceBounds g where
  region := R
  upper := C
  lower := c₀
  cost := max 1 (3 * Emax + Emax ^ 3)
  hu := hC
  hl := hc
  hc := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- The numerical cost condition of `SignedSamples.fibre_of_gates`.
The first hypothesis is `InternalSheets.Format.size`. -/
theorem cost_le_ofControl {E₀ Emax : ℝ} (h₀ : 0 ≤ E₀) (h : E₀ ≤ Emax) :
    3 * E₀ + E₀ ^ 3 ≤ (ofControl R hC hc Emax).cost :=
  (add_le_add (by gcongr : 3 * E₀ ≤ 3 * Emax)
    (pow_le_pow_left₀ h₀ h 3)).trans (le_max_right _ _)

end SectionConjecture.LogBound.MarkedCatalogue.TraceBounds

namespace SectionConjecture.LogBound.TorusLevels.PricePlan

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds
open MarkedDraws MarkedCentres PriceRows Scales TorusCharts
open MarkedCatalogue MarkedSelection Construction ProgramModes

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U : Opens D} {w : Working U} {z₀ : Regime}

/-- At the prepared threshold the trace estimate and both endpoint
inclusions hold for every admitted exponent. The trace constant is chosen
before the list, and only the delay and envelope coefficient change. -/
theorem prepare_trace (R : TraceRows.Region f.π.a) {C c₀ : ℝ}
    (hC : 0 < C) (hc : 0 < c₀) (Emax : ℝ) (hz : 1 - r.window.δ / 2 ≤ z₀.βmax) :
    ∃ A > (0 : ℝ), ∀ g : PricePlan r E B t w, ∃ a : PreparedPlan r E B t w z₀,
      a.trace = TraceBounds.ofControl R hC hc Emax ∧
      (∃ I C', a.plan = g.delayFor I C') ∧
      ∀ i, a.plan.threshold ≤ i →
        let k : ℝ := r.round.k i
        R.Uniform r.window.toBand k C c₀ A ∧
        ∀ α σ, r.window.admits α σ → R.ContainsBoth (C * k) (c₀ * k ^ σ) := by
  obtain ⟨A, hA, h⟩ := R.admitted r.window.toBand hC hc
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  obtain ⟨I, hI⟩ := eventually_atTop.1 (hk.eventually h)
  refine ⟨A, hA, fun g => ?_⟩
  let g' := { g with delay := max g.delay I }
  obtain ⟨a, ha, J, C', he⟩ :=
    g'.prepare (TraceBounds.ofControl R hC hc Emax) hz
  have he' : a.plan = g.delayFor (max I J) C' := by
    rw [he]
    simp only [delayFor, g', max_assoc]
  refine ⟨a, ha, ⟨_, _, he'⟩, fun i hi => hI i ?_⟩
  rw [he'] at hi
  exact (le_max_left I J).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hi))

end
end SectionConjecture.LogBound.TorusLevels.PricePlan
