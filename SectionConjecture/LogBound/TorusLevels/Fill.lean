import SectionConjecture.LogBound.TorusLevels.Details

/-!
# Simultaneous realization of both scalar tests and the signed catalogue

Sections 20–24 of the traced proof. Both lists use the same
centres at the original level of the mesh.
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

/-- Fit the extra graph row, the ordinary rows and thermal tests,
and the entire signed list in one prescription. The frame estimates
of both types hold on every retained copy of an outcome. -/
theorem fill (A : SmallDivision.Patch T ℂ_[p])
    (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r) (hw : U.W ⊆ MarkedJets.domain H) :
    Fill r E B t d Y place b₀.frame b₀.Verified := by
  let _ := place.valuation
  have h := TorusLevels.enough (b := TorusSamples.amount L b₀.order r he)
    (c := OrdinarySamples.amount r H b₀.order (old he)) b₀.env
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ f.π.F))
  refine CatalogueLevels.fill (g := b₀.first) (place := place) A H b₀.order pair
    b₀.capacity hs hr hw (old he) h.2 b₀.positive b₀.Details ?_
  filter_upwards [eventually_ge_atTop b₀.threshold, b₀.details] with i ht hu ha P C
  exact ⟨b₀.base i P C, b₀.checked i P C, b₀.bundle i ht ha P C, hu ht ha P C⟩

end ListData

end
end SectionConjecture.LogBound.TorusLevels
