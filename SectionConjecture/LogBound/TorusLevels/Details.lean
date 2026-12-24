import SectionConjecture.LogBound.TorusLevels.Verified

/-!
# Frame control for the selected graph

Section 23.8. The additional test is evaluated on all draws.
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

omit [IsAlgClosed k] in
/-- The issued level still carries the first scalar row. -/
theorem present (i : ℕ) (ht : b₀.threshold ≤ i)
    (ha : MarkedLimits.Accurate r D b₀.watch i)
    (P : Packet r E D B U.W t i w.w.q) (C : ∀ a : P.Label, Centre P a H) :
    TorusSamples.Present L hv (b₀.level i ht ha P C) C b₀.order := by
  let _ := place.valuation
  exact TorusLevels.retain L hv (b₀.bundle i ht ha P C)
    (TorusSamples.present L hv b₀.first P d (b₀.params i P) Y C b₀.order Nat.zero_lt_one)

omit [IsAlgClosed k] in
/-- The issued level and frame estimates on the enlarged list
work uniformly for all packets on the same tail. -/
theorem details :
    ∀ᶠ i in atTop, ∀ (ht : b₀.threshold ≤ i)
      (ha : MarkedLimits.Accurate r D b₀.watch i)
      (P : Packet r E D B U.W t i w.w.q) (C : ∀ a : P.Label, Centre P a H),
        b₀.Details i (b₀.level i ht ha P C) C := by
  filter_upwards [TorusSamples.uniform L b₀.order r b₀.positive] with i hi ht ha P C
  have hp := b₀.present i ht ha P C
  exact ⟨rfl, ⟨ht, ha, rfl⟩, hp, hi hv (b₀.level i ht ha P C) C hp⟩

end ListData

end
end SectionConjecture.LogBound.TorusLevels
