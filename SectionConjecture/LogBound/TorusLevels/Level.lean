import SectionConjecture.LogBound.TorusLevels.Data

/-!
# The issued catalogue with both scalar tests

Section 23.8 and Theorem 19.1. One exact equality fixes the
chosen program, with its original centres, before any later
subsequence or cloud is selected.
-/

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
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

/-- The initial level has the chosen parameters and one
scalar entry on the original draw. -/
def base (i : ℕ) (P : Packet r E D B U.W t i w.w.q)
    (C : ∀ a : P.Label, Centre P a H) : Content b₀.first d Y P :=
  TorusSamples.initial L hv b₀.first P d (b₀.params i P) Y C b₀.order

/-- Use both scalar allowances on the prescribed signed
comparison data. Keep the exact readings. -/
def bundle (i : ℕ) (ht : b₀.threshold ≤ i) (hw : MarkedLimits.Accurate r D b₀.watch i)
    (P : Packet r E D B U.W t i w.w.q) (C : ∀ a : P.Label, Centre P a H) :
    let _ := place.valuation
    Bundle (b₀.base i P C).level C b₀.order pair place.phases b₀.capacity :=
  let _ := place.valuation
  (b₀.program i ht hw P C).bundle (f₀ := Module.finrank ℚ f.π.F)
    (L := maximum L r he b₀.order) rfl

/-- The level on the complete frame, still indexed by the same
packet and centres as the graph test. -/
def level (i : ℕ) (ht : b₀.threshold ≤ i) (hw : MarkedLimits.Accurate r D b₀.watch i)
    (P : Packet r E D B U.W t i w.w.q) (C : ∀ a : P.Label, Centre P a H) :
    Level r E B t d Y b₀.frame.plan i :=
  let _ := place.valuation
  (b₀.bundle i ht hw P C).level

/-- One equality covering both scalar tests, every signed
program and the table of readings. -/
def Issued (i : ℕ) (v : Level r E B t d Y b₀.frame.plan i)
    (C : ∀ a : v.pkt.Label, Centre v.pkt a H) : Prop :=
  ∃ ht hw, b₀.level i ht hw v.pkt C = v

end ListData

end
end SectionConjecture.LogBound.TorusLevels
