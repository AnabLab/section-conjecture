import SectionConjecture.LogBound.OrdinarySamples.Row
import SectionConjecture.LogBound.RowAssembly.Outcome
import SectionConjecture.LogBound.RowExtension.Levels

/-!
# The common ordinary embedding of a retained experiment

Section 17.3. A successful draw certifies one catalogue at all its retained rotations.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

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

variable {F : Prescription D} (v : Level r E B t d Y F i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H) (R : ℕ)

/-- A fixed family of centres appears in the ordinary test on
the original cloud. It precedes the choice of subsequence,
successful replica and cloud point. -/
def Present : Prop :=
  ∀ n j, ∃ b, v.cloud.rows n j b =
    v.pkt.ordinaryRow F.w d v.params Y (fun a => ordinary (C a) R) n

/-- The ordinary row is a function of the common label and
complex embedding. Success at the origin of just one successful
replica certifies its reading for the whole experiment. -/
theorem pass (h : Present v C R) (sel : ℕ → ℕ)
    (o : (v.stage.T.retain sel).experiment.Outcome) :
    Passed (C (v.basePoint sel o).2.1) R (v.basePoint sel o).2.2.1 := by
  obtain ⟨j, hj⟩ := o.often.exists
  obtain ⟨a, ha⟩ := (o.origin hj).exists
  obtain ⟨b, hb⟩ := h (sel (o.index a)) j
  have hs := (v.accepted sel o ha).2.2 b
  rw [hb] at hs
  exact OrdinarySamples.selected F.w v.pkt d v.params Y C R hs

end
end SectionConjecture.LogBound.OrdinaryLevels
