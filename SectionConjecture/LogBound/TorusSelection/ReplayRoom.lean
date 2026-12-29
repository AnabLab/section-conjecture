import SectionConjecture.LogBound.TorusSelection.MakeDesign

/-!
# The H capacity at the issued design

Trchoice 61–107 and 371–425. The booked width and the score reserve
are both available from the original packet. Use the score of its
displayed H design and the same quarter tolerance as the other tests.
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

open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}

open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite

variable {q : WorkingAt z} {v : BudgetAt z} {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} {ins : PriceInputs q cert}
    {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The whole book fits under the enlarged envelope. This applies
before the selection of the H entry at any label. -/
theorem PriceInputs.Prepared.menu_limit {w₀ : Charges q j} {G₁ : ℕ → ℝ}
    (p₀ : ins.Prepared j w₀ G₁ pl) :
    ((ins.books j).N : ℝ) ≤ pl.plan.env.F := by
  obtain ⟨_, _, _, _, _, h, _⟩ := p₀
  have hc : (ins.books j).ceiling w₀.terminal ≤ pl.plan.env.F :=
    (le_max_right w₀.base.env.F _).trans ((le_max_left _ _).trans h.format)
  exact (le_max_left _ _).trans hc

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Use zero delay for the given spread. The score is independent of
both the release window and the later choice of terminal actions. -/
theorem Charges.OnPacket.replay_score {w₀ : Charges q j} {G₁ : ℕ → ℝ}
    (paid : w₀.OnPacket (ins.books j) G₁ pl) (i : ℕ) (hi : pl.plan.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q)
    {L₁ : Type} [CommRing L₁] [IsDomain L₁] (lifts : ℕ+)
    (spread : SpreadFrames L₁ (2 * f.π.a) a.d pl.plan.Active)
    (pick : Request (2 * f.π.a) a.d → pl.plan.Active → Choices st.formats tf)
    (sel : ∀ ν y, spread.five ν y = (ins.books j).templates (ν, pick ν y))
    (ν : Request (2 * f.π.a) a.d) (y : pl.plan.Active) :
    let entry := (ins.books j).entry ν (pick ν y) .H
    (entry.plan.design entry.pick).pair.scoreBound + (pl.plan.cutoff + z.δ / 100 / 4) ≤
      pl.plan.env.F := by
  intro entry
  obtain ⟨_, _, days⟩ := paid i hi P L₁ lifts spread pick sel
  obtain ⟨d, _, _, hη, _, _, packet⟩ := days 0
  have design := (packet ν y .H).1
  rw [show entry.plan.design entry.pick = _ from design, ← hη]
  exact d.room 0 j ν y .H

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
