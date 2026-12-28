import SectionConjecture.LogBound.TorusSelection.PricePackets
import SectionConjecture.LogBound.TorusLevels.TraceRegions

/-!
# The chosen lists on the actual trace regions

Trmean 126–133 and trchoice 371–425. Prepare once for all the opens.
The packet, alternative, delay and number of lifts can be given later.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The plan equalities are the inputs of `ListTerms.packet`.
Retain the delay and trace estimates for the very same choice. -/
theorem PriceData.prepare {M : Type*} (b₀ : PriceData q v M)
    (hε : 0 < b₀.terms.ε) (ok : ℕ → ℕ → Prop) (late : ∀ j, ∀ᶠ i in atTop, ok j i)
    (R : ℕ → TraceRows.Region f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) :
    ∃ b : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime,
      Tendsto (fun j => (b j).plan.depth) atTop atTop ∧
      ∀ j, let t := b₀.terms.lists j
           let n := Prescription.limit t.sizes
           let g := t.plan.base t.Λ v.regime (max j t.floor) n
           (b j).trace = MarkedCatalogue.TraceBounds.ofControl (R j) hC hc (b₀.terms.Emax j) ∧
           (∃ I C', (b j).plan = (g.register t.Λ v.regime n).delayFor I C') ∧
           t.plan.Fits t.Λ v.regime (max j t.floor) n (b j).plan ∧
           ∃ A > (0 : ℝ), ∀ i, (b j).plan.threshold ≤ i →
             let k : ℝ := a.r.round.k i
             ok j i ∧ b₀.terms.bound ≤ k ^ b₀.terms.ε ∧
             (R j).Uniform a.r.window.toBand k C c₀ A ∧
             ∀ α σ, a.r.window.admits α σ → (R j).ContainsBoth (C * k) (c₀ * k ^ σ) := by
  let t := b₀.terms.lists
  have hk : Tendsto (fun i => (a.r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.r.round.increasing.tendsto_atTop
  have power := ((tendsto_rpow_atTop hε).comp hk).eventually (eventually_ge_atTop b₀.terms.bound)
  choose I hI using fun j => eventually_atTop.1 ((late j).and power)
  let qs := fun j => { (t j).plan with delay := max (t j).plan.delay (I j) }
  obtain ⟨b, grows, h⟩ := Prescription.exists_prepared_regions (v := q.w) qs
    (fun j => (t j).sizes) (fun j => (t j).floor) R hC hc b₀.terms.Emax b₀.quote.exponents
  refine ⟨b, grows, fun j => ?_⟩
  obtain ⟨trace, ⟨J, C', eq⟩, -, A, ha, hb⟩ := h j
  let l := t j
  let n := Prescription.limit l.sizes
  let g := l.plan.base l.Λ v.regime (max j l.floor) n
  have he : (b j).plan = (g.register l.Λ v.regime n).delayFor (max (I j) J) C' := by
    rw [eq]
    change ({g.register l.Λ v.regime n with delay := max l.plan.delay (I j)}).delayFor J C' = _
    simp only [PricePlan.delayFor, max_assoc]
    rfl
  refine ⟨trace, ⟨_, _, he⟩, ?_, A, ha, fun i hi => ?_⟩
  · rw [he]
    exact Prescription.fits_delayFor ..
  · have hi' : I j ≤ i := by
      rw [he] at hi
      exact (le_max_left _ J).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hi))
    exact ⟨(hI j i hi').1, (hI j i hi').2, hb i hi⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
