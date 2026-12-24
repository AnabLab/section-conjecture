import SectionConjecture.LogBound.RowExtension.Reports
import SectionConjecture.LogBound.MarkedSelection.Filling

/-!
# Adding tests before the selection of levels

Section 23.8. Increase the size of a fixed list without selecting a new packet or a new mesh.
-/

namespace SectionConjecture.LogBound.RowExtension

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly CostedLists MarkedSelection

variable {R : Roof qbar Set.univ} {d M : ℕ} {g : Frame D}
  (u : Level r E B t d R g.plan i)

/-- Allocate exactly the additional number of rows, leaving the
watch list, neighborhoods and payment constants fixed. -/
def extendFrame (g : Frame D) (M : ℕ) : Frame D :=
  { g with format := { g.format with count := g.format.count + M } }

/-- A fixed number of additional numerical tests per mesh
and replica, on the old packet and parameters. -/
abbrev Extras (M : ℕ) := ∀ n, ℕ → Fin M → Entry (u.pkt.draw g.work.w d u.params R n)

/-- A level with the extended list and the original reports. -/
def extend (extra : Extras u M) : Level r E B t d R (extendFrame g M).plan i :=
  ⟨u.pkt, u.params, append u.cloud extra, reports u.cloud extra u.reports⟩

/-- Verify the extra tests on the underlying experiment, before
the selection of any sequence. All further information is required
on the very same extended level. -/
theorem fill {place : Reverse.Place p}
    (Q : ∀ i, Level r E B t d R (extendFrame g M).plan i → Prop)
    (h : Fill r E B t d R place g (fun i v =>
      let _ := place.valuation
      ∃ extra : Extras v M, Additional extra place.phases g.format.env ∧ Q i (extend v extra))) :
    Fill r E B t d R place (extendFrame g M) Q := by
  let _ := place.valuation
  filter_upwards [h] with i hi ha P
  obtain ⟨z, hz, extra, he, hQ⟩ := hi ha P
  exact ⟨⟨z.v, append z.cloud extra, reports z.cloud extra z.report⟩,
    checks z.cloud extra hz he, hQ⟩

end
end SectionConjecture.LogBound.RowExtension
