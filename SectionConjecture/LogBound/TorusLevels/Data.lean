import SectionConjecture.LogBound.TorusLevels.Front

/-!
# Finite torus data at a list precision

Theorem 19.1 and §23.8. Both sets of scalar matrix tests refer
to the very same centres as the signed programs. Only the original
price envelope is required on the programs.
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

/-- The finite signed programs with the enlarged matrix entry
already present in the original list. -/
structure ListData (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (place : Reverse.Place p) (pair : Pair p Y)
    (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
    (he : α.exponent + e ≤ C₁) {U : Opens D} (w : Working U) where
  order : ℕ
  tolerance : ℝ
  positive : 0 < tolerance
  capacity : ℕ
  env : Envelope
  watch : Finset D.S
  params : ∀ i, Packet r E D B U.W t i w.w.q → Parameters
  threshold : ℕ
  program :
    let _ := place.valuation
    let g := front L r he order U w watch env
    ∀ i, threshold ≤ i → MarkedLimits.Accurate r D watch i →
      ∀ P : Packet r E D B U.W t i w.w.q, ∀ C : ∀ a : P.Label, Centre P a H,
        Raw (TorusSamples.initial L hv g P d (params i P) Y C order).level C order pair
          place.phases env capacity

namespace ListData

variable (b₀ : ListData r E B t d place pair L hv he w)

/-- The frame with the single slot for the full torus test. -/
def first : Frame D := front L r he b₀.order U w b₀.watch b₀.env

/-- The other scalar test and all signed comparisons are
added to the first frame. -/
def frame : Frame D := extendFrame (extendFrame b₀.first 1) b₀.capacity

end ListData

end
end SectionConjecture.LogBound.TorusLevels
