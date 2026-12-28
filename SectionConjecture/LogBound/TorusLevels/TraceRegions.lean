import SectionConjecture.LogBound.TorusLevels.GrowingPlans

/-!
# One trace region at each working open

Trmean 126–133 and addendum §23.8. The mesh, price ceiling and growing
depths must remain fixed by the original prescriptions, even when the
period region varies with the chosen working open.
-/

set_option autoImplicit false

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

variable [Algebra f.π.F ℂ]
  {U : Opens D} {w : Working U} {z₀ : Regime}

open Volume CostedLists
namespace Prescription
variable [NumberField f.π.F] {O : ℕ → Opens D} {v : ∀ j, Working (O j)}

/-- Choose one prepared family for the specified sequence of trace regions. -/
theorem exists_prepared_regions {τ : ℕ → Type} [∀ j, Finite (τ j)]
    (qs : ∀ j, Prescription r E B t (v j) (τ j))
    {ι : ℕ → Type} [∀ j, Finite (ι j)] (m : ∀ j, ι j → ℕ) (floor : ℕ → ℕ)
    (R : ℕ → TraceRows.Region f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (Emax : ℕ → ℝ) (hz : 1 - r.window.δ / 2 ≤ z₀.βmax) :
    ∃ a : ∀ j, PreparedPlan r E B t (v j) z₀,
      Tendsto (fun j => (a j).plan.depth) atTop atTop ∧
      ∀ j, let n := limit (m j)
           let u := max j (floor j)
           let g := (qs j).base (ι j) z₀ u n
           (a j).trace = TraceBounds.ofControl (R j) hC hc (Emax j) ∧
           (∃ I C', (a j).plan = (g.register (ι j) z₀ n).delayFor I C') ∧
           (qs j).Fits (ι j) z₀ u n (a j).plan ∧
           ∃ A > (0 : ℝ), ∀ i, (a j).plan.threshold ≤ i →
             let k : ℝ := r.round.k i
             (R j).Uniform r.window.toBand k C c₀ A ∧
             ∀ α σ, r.window.admits α σ → (R j).ContainsBoth (C * k) (c₀ * k ^ σ) := by
  choose a ha using fun i => exists_prepared (r := r) (E := E) (B := B) (t := t) (z₀ := z₀)
    qs m floor (R i) hC hc Emax hz
  refine ⟨fun j => a j j, tendsto_atTop_mono (fun j => (le_max_left j (floor j)).trans
    ((ha j).2 j).2.2.1.depth_eq.ge) tendsto_id, fun j => (ha j).2 j⟩

end Prescription
end
end SectionConjecture.LogBound.TorusLevels.PricePlan
