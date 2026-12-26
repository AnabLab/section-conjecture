import SectionConjecture.LogBound.TorusLevels.Data
import SectionConjecture.LogBound.MarkedCatalogue.NegativeOrders

/-!
# Numbering the receiver rows in a list

Proof-BranchPrograms §5 and trchoice 406–421. The family of
permutations can read the successful sample. It changes neither
the charged series nor the location of an entry in its table.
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
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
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
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

variable {place : Reverse.Place p} {pair : Pair p Y} {he : α.exponent + e ≤ C₁}
  {U : Opens D} {w : Working U}

namespace ListData

variable (b₀ : ListData r E B t d place pair L hv he w)

/-- A choice of the common-to-arc bijection on the original
family of centres, for every successful H query. -/
abbrev Matching :=
  let _ := place.valuation
  ∀ i ht hw P C, (b₀.program i ht hw P C).table.Matching

/-- Identity order is available when the original numbering
already agrees with the receiver matching. -/
def identity : b₀.Matching :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Equiv.refl _

/-- Use the actual receiver order on the same price plan.
All three projections for the arithmetic bounds are retained. -/
def matched (e : b₀.Matching) : ListData r E B t d place pair L hv he w :=
  { b₀ with
    program := by
      let _ := place.valuation
      intro _ _ i hi ha P C
      let p := b₀.program i hi ha P C
      exact { p with table := p.table.matched (e i hi ha P C) } }

end ListData
end
end SectionConjecture.LogBound.TorusLevels
