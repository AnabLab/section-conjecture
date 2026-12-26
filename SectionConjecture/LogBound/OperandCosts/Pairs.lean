import SectionConjecture.LogBound.OperandCosts.Placements
import SectionConjecture.LogBound.OperandCosts.Depths
import SectionConjecture.LogBound.TorusLevels.PacketDepths

/-!
# Unstruck operand pairs of the priced placements

Trmean 190–222 and Proof-PrescribedRows §§4, 6–8. Install the main
rows and internal H rows and recover their marked data.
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

variable {g P hi V T} {A : g.Placements P hi V T} (u : A.Priced)

/-- Numerical bounds fixed before the raw cloud is chosen. -/
structure Prices (g : PricePlan r E B t w) (i : ℕ) (z : Regime) (N : ℕ) where
  growth : ℝ
  one : 1 ≤ growth
  logarithm : 5 * growth ≤ g.env.C * (1 + Real.log (r.round.k i)) ^ g.env.degree
  fee : 5 * (N * (2 * z.lo / z.hi)) ≤ g.allowance * g.env.F

variable (cost : Prices g i z T.limit)

/-- Assemble both operands at the signal of the actual calendar.
The internal H copy reads the same instruction as the main H copy.
No order, sign or mesh address has been used yet. -/
def Priced.pairs :
    g.OperandPairs P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) where
  margin := u.margin
  positive := u.positive
  main n j hn ν y t a := (u.fits n j hn ν y t a).registered T ν y t
  internal n j hn ν y a := ((u.inside n j hn ν y a).fits
    (u.fits n j hn ν y .H a)).registered T ν y .H
  growth := cost.growth
  one := cost.one
  logarithm := cost.logarithm
  fee := cost.fee

attribute [local instance] Banks.finite Banks.ports Banks.field Banks.number

variable {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
  (ν : Request (2 * f.π.a) d) (y : g.Active) (a : P.Label)
  (l : Fin ((g.issuedCounts P hi V T).len n j ν y))

/-- Recover the precise main sheet after installation. -/
theorem Priced.main_row (t : LogBound.Test) :
    ((u.pairs cost).main n j hn ν y t a).block.rows l =
      (((A.main n j hn ν y t a).row l).sheet (signal (r.round.k i) j) false).data := rfl

/-- Recover the internal H sheet with the same leaf gates and
projections, and both final actions replaced by identities. -/
theorem Priced.internal_row :
    ((u.pairs cost).internal n j hn ν y a).block.rows l =
      (((A.main n j hn ν y .H a).row l).internal.sheet (signal (r.round.k i) j) false).data :=
  OperandCosts.internal_row T ν y .H (u.fits n j hn ν y .H a) (u.inside n j hn ν y a) l

end Placements

end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
