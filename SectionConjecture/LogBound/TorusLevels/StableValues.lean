import SectionConjecture.LogBound.TorusLevels.PacketGrid
import SectionConjecture.LogBound.OperandCosts.MainValues

/-!
# Values at the stable length in the issued packet

Trchoice 371–425 and trmean 190–222. In each direction the unpadded
trial uses the main bank with the original strike. Transfer the row
number along the same length equality as the trial, retaining the
price of the chart before the reduction of the budget.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance packetValuesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance packetValuesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance packetValuesArena : Arena.Facts := Arena.Facts.holds

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}
  {n j : ℕ}

open PricePlan OperandLetters OperandSheets OperandCosts PricePlan.Placements
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}
    (v : a.Framed E₁ lifts i hi P d Y)

variable {ns ds : ℕ} [NeZero ns] [NeZero ds]
    {A : a.plan.ProgramPlacements P hi (a.calendar i hi)
      ((v.frame.table lifts).prescription.instructions v.delay) ns ds}
    (q : A.Priced) {η : ℝ} (hη : 0 < η)
    (room : a.plan.ScoreRoom ((v.frame.table lifts).prescription.instructions v.delay) η)
    (cost : Prices a.plan i z₀ ((v.frame.table lifts).prescription.instructions v.delay).limit)
    (hn : v.issue.programs.start j ≤ n)
    (e : Presc (v.issue.programs.alts j) (a.plan.mesh P j).mesh.Q (2 * f.π.a) d)
    (ℓ : P.Label) {D₀ : Design} {N : ℕ}
    {A₀ : Banks D₀ N ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)}
    (s₁ : GrowthBudget A₀.K A₀.e)
    (a₀ : A₀.Fits (P.two w.w) n j
      (a.plan.cutoff + fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R) a.plan.env)

set_option maxHeartbeats 400000 in
/-- The arithmetic operands are fixed before the sample. Only the
main bank has to equal the reduced chart bank at this label. -/
def Framed.AtGrid : Prop :=
  v.operands = q.fixedPairs hη room cost →
  ∀ (len : v.issue.programs.len n j e.ν e.alt = N),
    D₀ = ((v.frame.table lifts).prescription.instructions v.delay).design n j e.ν e.alt e.test →
    HEq (A₀.reprice s₁) (A.main n j hn e.ν e.alt e.test ℓ) →
    ∀ {ρ : Type} (x : Arch (a.plan.params i P) n ρ) (ε : Bool) (f : Fin N),
      ((v.issue.programs.sourceRows hn e ℓ).source (a.plan.params i P) ε).values x
          (Fin.cast len.symm f) =
        ((gridRows (c := a.plan.params i P) (a₀.price false) p (fixedMargin_pos hη (P.two w.w) j)
          a.plan.allowance (v.issue.programs.weight n j e.ν e.alt e.test)
          (a.plan.strike_bound P e.strike) e.order).source (a.plan.params i P) ε).values x f

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Both signs on the original grid, including the main reading at H. -/
theorem Framed.at_grid : v.AtGrid q hη room cost hn e ℓ s₁ a₀ := by
  intro issued len he bank ρ x ε f
  subst N
  rw [v.grid_source hn e ℓ, issued]
  exact congrFun (q.main_values hη room cost hn s₁ a.plan.allowance
    (v.issue.programs.weight n j e.ν e.alt e.test) (a.plan.strike_bound P e.strike)
    e.order ε x a₀ he bank) f

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
