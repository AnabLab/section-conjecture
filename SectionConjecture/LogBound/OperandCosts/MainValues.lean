import SectionConjecture.LogBound.OperandCosts.ProgramPairs
import SectionConjecture.LogBound.OperandCosts.Reprice

/-!
# Exact values of the prescribed grid at a live entry

Trchoice 371–425. The completed packet uses one step per replica,
including at H. Identify the main bank only. The internal H bank has
its own fixed expansion and numbering.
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

namespace ProgramPlacements
open ArchOutput OperandLetters Placements
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

attribute [local instance] Banks.finite Banks.field Banks.number

variable {g P hi V T} {ns ds : ℕ} [NeZero ns] [NeZero ds]
    {A : g.ProgramPlacements P hi V T ns ds} (q : A.Priced)
    {η : ℝ} (hη : 0 < η) (room : g.ScoreRoom T η)
    (cost : Placements.Prices g i z T.limit)
    {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν : Request (2 * f.π.a) d} {y : g.Active} {a : P.Label} {τ : LogBound.Test}
    {D₀ : Design}
    {A₀ : Banks D₀ ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)}
    (s₁ : GrowthBudget A₀.K A₀.e)
    (U₁ V₁ : ℝ) {x₀ : ℝ} (hx : |x₀| ≤ g.cutoff) (dir ε : Bool)
    {ι : Type} (x : Arch (g.params i P) n ι)
    (a₀ : A₀.Fits (P.two w.w) n j
      (g.cutoff + fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R) g.env)

set_option maxHeartbeats 400000 in
/-- Registering a repriced bank leaves both original observations
unchanged in each order, including the lead of the H program. -/
theorem Priced.main_values (he : D₀ = T.design n j ν y τ)
    (h : HEq (A₀.reprice s₁) (A.main n j hn ν y τ a)) :
    ((gridRows (c := g.params i P) ((q.fixedPairs hη room cost).main n j hn ν y τ a)
      p (fixedMargin_pos hη (P.two w.w) j) U₁ V₁ hx dir).source (g.params i P) ε).values x =
    ((gridRows (c := g.params i P) (a₀.price false)
      p (fixedMargin_pos hη (P.two w.w) j) U₁ V₁ hx dir).source (g.params i P) ε).values x := by
  subst D₀
  have fit := q.fixedFits room n j hn ν y τ a
  rw [show (q.fixedPairs hη room cost).main n j hn ν y τ a =
      fit.registered T ν y τ by rfl]
  generalize A.main n j hn ν y τ a = paid at fit h ⊢
  have hid := eq_of_heq h
  subst paid
  rfl

end ProgramPlacements
end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
