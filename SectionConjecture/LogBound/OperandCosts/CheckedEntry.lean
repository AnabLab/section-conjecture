import SectionConjecture.LogBound.OperandCosts.Transfer
import SectionConjecture.LogBound.OperandCosts.Retained

/-!
# Checking the physical bank before registry

Trchoice 34–107 and 165–206. Use the prices proved on the
physical chart. The design equality then gives the occupied
entry of the calendar, in either order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : OperandLetters.Instructions (2 * f.π.a) d g.Active)

open SignedSamples OperandSheets OperandCosts
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

namespace Placements
open ArchOutput OperandLetters

variable {g P hi V T} (u : Input g P hi V T)
    {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν : Request (2 * f.π.a) d} {y : g.Active} {a : P.Label}
    (q : (fill u).Priced) (cost : Prices g i z T.limit)
    {D₀ : Design}
    {A : Banks D₀ ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)}
    (I : Inside A) {τ : LogBound.Test} (he : D₀ = T.design n j ν y τ)

/-- Use both physical estimates on H. On each of the other four tests
only the first estimate is needed and the internal data may be ignored. -/
theorem Checked.of_entry {C₁ C₂ : ℝ}
    (main : A.Fits (P.two w.w) n j g.cutoff g.env)
    (inside : τ = .H → I.Paid (P.two w.w) n j g.env)
    (common : τ ≠ .H → Common A g.env.F (commonHeight w.w P) y.1.exponent
      cost.growth C₁ C₂ (OperandPairs.orders hn y))
    (arc : τ = .H → OperandCosts.Lead A g.env.F r.window.toBand y.1.val.val.1 y.1.exponent
      cost.growth C₁ C₂ (OperandPairs.orders hn y) ∧
      Common I.banks g.env.F (commonHeight w.w P) y.1.exponent
        cost.growth C₁ C₂ (OperandPairs.orders hn y)) :
    Checked g P hi V T cost n j hn ν y τ (I.entry he) C₁ C₂ where
  main := (I.entry_fits he).mpr main
  inside h := (I.entry_paid he).mpr (inside h)
  common h := (I.entry_common he).mpr (common h)
  arc h := (I.entry_arc he).mpr (arc h)

end Placements
end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
