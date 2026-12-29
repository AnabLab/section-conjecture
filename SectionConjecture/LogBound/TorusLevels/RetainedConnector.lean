import SectionConjecture.LogBound.LocalSplitting.ProjectorConnector
import SectionConjecture.LogBound.TorusLevels.RetainedCover
import SectionConjecture.LogBound.MarkedCentres.LeftReading
import SectionConjecture.LogBound.MarkedSelection.Retained

/-!
# The common connector at the actual retained point

Use the shrinking condition of the chosen catalogue on the full
schedule. The projection identity fixes the endpoint at the embedding
of the retained row, with no change of lift or ground field.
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

open LocalSplitting.Receiver.Pullback
attribute [local instance] JointPlan.Centres.Place.field

set_option maxHeartbeats 400000 in
/-- Choose the common path for any registered finite tests. The set
containing their intersection can depend on the actual embedding. -/
theorem retained_connector (narrow : Narrows (fun j => (P j).frame))
    (S : Finset (Localization.Away V.den)) {ε : ℝ} (pos : 0 < ε) :
    let ν := retainedEmbedding q u₀ C
    let origin := (Fractions.lift V.den l.T.origin (isUnit_iff_ne_zero.mpr V.regular)).toRingHom
    ∀ᶠ i in atTop, ∀ N : Set (Sol (algebraMap ℤ ℂ) (Localization.Away V.den)),
      (∀ z : Sol (algebraMap ℤ ℂ) (Localization.Away V.den),
        (∀ a ∈ S, dist (z a) (ν i (origin a)) < ε) → z ∈ N) →
      ∃ path : C(unitInterval, N),
        (path 0).val.toRingHom = (ν i).comp origin ∧
        (path 1).val.toRingHom = (ν i).comp (retainedArgument q u₀ C i) := by
  intro ν origin
  have small := principal_connector f.π.toProjector l.T V.den
    (isUnit_iff_ne_zero.mpr V.regular) S pos
  filter_upwards [(q.toward u₀ narrow).eventually small] with i close N inside
  let e := retained u₀ i
  let b := (e.basePoint (thin u₀ i) (result u₀ i)).2
  let m := C i b.1
  let φ := arch e (thin u₀ i) (result u₀ i)
  have eq := arch_eq e (thin u₀ i) (result u₀ i)
  obtain ⟨path, start, finish, test⟩ := close (ν i) (m.g.q (r.level (MarkedLimits.index u₀ i)))
    (TorusCharts.marked_unit hv m.g _) (m.arch_incl b.2.1 φ eq) (m.arch_projection b.2.1 φ eq)
  exact ⟨⟨fun t => ⟨path t, inside _ (test t)⟩, path.continuous.subtype_mk _⟩,
    start, finish⟩

end
end SectionConjecture.LogBound.TorusLevels
