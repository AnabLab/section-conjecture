import SectionConjecture.LogBound.OrdinaryLevels.Install
import SectionConjecture.LogBound.TestedSelection.Install

/-!
# The ordinary test together with the two thermal tests

Sections 17.3 and 23.8. Add the three tests on the original packet before taking any limits.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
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

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ]
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection OrdinarySamples

variable {d : ℕ} {Y : Roof qbar Set.univ}

open ThermalSamples RowExtension
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {g : Frame D} {place : Reverse.Place p}
  (A : SmallDivision.Patch T ℂ_[p]) (H : D.ListOnOpen z α K e) (R : ℕ) (pair : Pair p Y)

/-- Install the ordinary test and the two thermal tests on the
same preselected content. All further geometric requirements refer
to the resulting level. The additional row is the one charged in
§17.3, with one family of actual centres for all replicas. -/
theorem fill
    (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r) (hw : g.want.W ⊆ MarkedJets.domain H)
    (he : e ≤ C₁)
    (hc : Module.finrank ℚ f.π.F * (2 * amount r H R he) ≤
      g.format.env.F * g.format.env.C ^ 2)
    (Q : ∀ i, Level r E B t d Y (extendFrame g 1).plan i → Prop)
    (h : Fill r E B t d Y place g (fun i v =>
      ∀ C : ∀ a : v.pkt.Label, Centre v.pkt a H,
        Q i (TestedSelection.install pair (extend v (extra v C R))))) :
    Fill r E B t d Y place (extendFrame g 1) (fun i v =>
      Equipped v pair ∧ (∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H, Present v C R) ∧ Q i v) := by
  let _ := place.valuation
  filter_upwards [h] with i hi ha P
  obtain ⟨z, hz, hQ⟩ := hi ha P
  obtain ⟨C⟩ := centres P H A hs hr hw
  let y := extend z.level (extra z.level C R)
  have hy : Checks y.cloud place.phases g.format.env :=
    RowExtension.checks z.cloud _ hz (additional z.level C R place.phases he hc)
  exact ⟨⟨z.v, TestedSelection.enlarged pair y, TestedSelection.reports pair y⟩,
    TestedSelection.checks pair y hy, TestedSelection.equipped pair y,
    ⟨C, present z.level C R⟩, hQ C⟩

end
end SectionConjecture.LogBound.OrdinaryLevels
