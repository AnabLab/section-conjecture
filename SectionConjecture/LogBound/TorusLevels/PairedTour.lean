import SectionConjecture.LogBound.CatalogueLevels.PricedTours
import SectionConjecture.LogBound.TorusLevels.PairedMode

/-!
# The moving estimates at every passing paired mode

Trchoice 371–425. Use the extra fixed-mode test in the common
readiness condition of `SameExperiment`. No amplitude or pair of
rational parameters is chosen again.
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
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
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
local instance tourLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance tourDigit : Digit := ⟨2, Nat.prime_two⟩
local instance tourArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}


open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  (common arc : ℕ → ℚ → ℚ → ℕ → Prop)
open SeedEstimates.ArchSlice

/-- At the original mode and every lower mode, forgetting the extra
edge test gives exactly the two original readiness predicates. -/
theorem PairedAt.withoutEdges {i m : ℕ} {a s : ℚ}
    (h : g.PairedAt q u₀ M (y.withEdges common) arc i a s m) :
    g.PairedAt q u₀ M common arc i a s m := by
  obtain ⟨listed, low, high, ⟨hc, _⟩, ha, all⟩ := h
  exact ⟨listed, low, high, hc, ha, fun n hn hm =>
    ⟨(all n hn hm).1.1, (all n hn hm).2⟩⟩

/-- Use the issued list and both readiness conditions from the universal
amplitude clause of `SameExperiment`. The estimates apply to every
amplitude passing that clause with the strengthened common test. -/
theorem paired_tours {D₀ H₀ u₁ t₁ C G₀ : ℝ} {m₀ n₀ C₀ M₀ : ℕ}
    (price : OuterTariff D₀ H₀ u₁ t₁ C m₀ n₀ C₀ G₀ M₀)
    (period : y.PeriodEstimate)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀) (T : y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) (A : (y.region ha₀ R T).fields.E.calibration.Amplitudes)
    (a s : ℕ → ℚ)
    (passes : ∀ᶠ i in y.L.toFilter,
      g.PairedAt q u₀ M (y.withEdges common) arc i (a i) (s i) (A.m i))
    (imposed : ∀ᶠ i in y.L.toFilter, Calibration.Usable (r := Register.schedule u₀ r.round)
      (impose (y.region ha₀ R T) π).fields.ok i (A.m i)) :
    (∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (a i) (s i) (A.m i)) ∧
    y.TourTests D₀ H₀ u₁ t₁ C m₀ n₀ C₀ G₀ M₀ π A.m := by
  refine ⟨passes.mono fun _ h => PairedAt.withoutEdges g q u₀ M y common arc h, ?_⟩
  exact y.tour_tests price period ha₀ R T π A imposed (passes.mono fun _ h => h.2.2.2.1.2)

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
