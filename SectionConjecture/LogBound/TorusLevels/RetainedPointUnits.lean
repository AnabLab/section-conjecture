import SectionConjecture.LogBound.TorusCharts.CommonPointUnits
import SectionConjecture.LogBound.TorusLevels.ReservedRows

/-! Nonvanishing on the ordinary chart of the retained row. -/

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
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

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
attribute [local instance] retainedReferenceLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres TorusSamples

variable (q : Selected P) {ha : r.Affine} {z₀ : Construction.Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (C : ∀ j, ∀ a : (retained u₀ j).pkt.Label, Centre (retained u₀ j).pkt a H)

variable (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI) (R : ℕ)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    {ok : ℕ → Prop}

attribute [local instance] JointPlan.Centres.Place.field

/-- The entry bound applies to the label actually retained. It holds
before a path, a reference, or a branch of the logarithm is chosen. -/
theorem retainedRow_nonzero (hslots : TorusCharts.NonzeroEntries T z hv s)
    (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι)) :
    ∀ᶠ j in atTop, ∀ hj, ∀ i,
      (retainedRow q u₀ C graph smooth M R η ι U j hj).chart.ordinary i ≠ 0 := by
  filter_upwards [(MarkedLimits.grows u₀).eventually (hslots D r)] with j h
  intro hj i
  let b₀ := ((retained u₀ j).basePoint (thin u₀ j) (result u₀ j)).2
  exact h (retained u₀ j).pkt.point (C j b₀.1).g (r.level (MarkedLimits.index u₀ j)) i

end

end SectionConjecture.LogBound.TorusLevels
