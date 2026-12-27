import SectionConjecture.LogBound.TorusLevels.SourceRows
import SectionConjecture.LogBound.TorusLevels.FramedPackets
import SectionConjecture.LogBound.ArchOutput.IssuedWindow

/-!
# Complex rows of the unstruck frame operands

Trchoice 371–425. The two complex signs on the unpadded trial use
the main operand, including on H. The only index in the two mesh
directions that changes the gates is the direction bit.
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
local instance packetGridLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance packetGridDigit : Digit := ⟨2, Nat.prime_two⟩
local instance packetGridArena : Arena.Facts := Arena.Facts.holds

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}
  {n j : ℕ}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The installed loss has the same lead rows as the unsigned main
block. This fixes the branch of the five-term comparison before
evaluating the arc reading. -/
theorem Entries.main_source (v : a.Entries i hi P d Y)
    (hn : v.programs.start j ≤ n)
    (e : Presc (v.programs.alts j) (a.plan.mesh P j).mesh.Q (2 * f.π.a) d)
    (ℓ : P.Label) :
    v.programs.sourceRows hn e ℓ =
      (v.blocks.main n j hn e ℓ).gates.marked a.plan.allowance
        (v.programs.weight n j e.ν e.alt e.test) (a.plan.strike_bound P e.strike) := by
  by_cases he : e.test = .H
  · unfold PricePlan.WindowPrograms.sourceRows
    rw [dite_eq_left he]
    exact congrFun ((v.blocks.gates v.slices).five (a.ready i hi)
      a.bound n j hn e he).lead ℓ
  · unfold PricePlan.WindowPrograms.sourceRows
    rw [dite_eq_right he]
    rfl

variable {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Both signs of the actual issued entry use the original unstruck
operand at the specified label and the installed direction. -/
theorem Framed.grid_source (v : a.Framed E₁ lifts i hi P d Y)
    (hn : v.issue.programs.start j ≤ n)
    (e : Presc (v.issue.programs.alts j) (a.plan.mesh P j).mesh.Q (2 * f.π.a) d)
    (ℓ : P.Label) :
    v.issue.programs.sourceRows hn e ℓ =
      gridRows (c := a.plan.params i P) (v.operands.main n j hn e.ν e.alt e.test ℓ)
        p (v.operands.positive n j) a.plan.allowance
        (v.issue.programs.weight n j e.ν e.alt e.test)
        (a.plan.strike_bound P e.strike) e.order :=
  v.issue.main_source hn e ℓ

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
