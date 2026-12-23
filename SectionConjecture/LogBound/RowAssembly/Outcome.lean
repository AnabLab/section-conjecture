import SectionConjecture.LogBound.RowAssembly.Levels

/-!
# The actual marked data after selection

Lemma 23.2 and §23.8, following the order of Supplement 4.
Recover all support, template and original price conditions
on the selected subsequence.
-/

namespace SectionConjecture.LogBound.RowAssembly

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

namespace Level

variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)

/-- A common alternative and actual embeddings. These are
independent of the cloud index, replica and private rotation. -/
def basePoint :
    e.params.Base p e.pkt.Label (Request (2 * f.π.a) d) :=
  u.phase.1

/-- All actual prices and angles on the original list. -/
def point (a l : ℕ) :
    e.params.Point p e.pkt.Label (Request (2 * f.π.a) d) (sel (u.index a)) :=
  JointPlan.sample e.stage.setup sel u a l

/-- The selected row uses this very point. -/
theorem accepted {j a l : ℕ} (ho : u.ok j a l) :
    let n := sel (u.index a)
    let z := e.point sel u a l
    e.params.Good R n (e.pkt.Valid F.w d) z ∧ z ∉ e.cloud.exception n j ∧
      ∀ k, (e.cloud.rows n j k).cost z < 1 :=
  e.cloud.accepted sel u ho

/-- One successful replica suffices to impose all conditions
that are independent of the cloud and private phase. -/
theorem valid : e.pkt.Valid F.w d (e.basePoint sel u).2 := by
  obtain ⟨j, hj⟩ := u.often.exists
  obtain ⟨a, ha⟩ := (u.origin hj).exists
  exact (e.accepted sel u ha).1.1

/-- The support tests then hold simultaneously for all levels
and all private angles along a tail of the original sequence. -/
theorem good : ∀ᶠ a in atTop, ∀ l, e.params.Good R (sel (u.index a))
    (e.pkt.Valid F.w d) (e.point sel u a l) := by
  obtain ⟨j, hj⟩ := u.often.exists
  filter_upwards [u.origin hj] with a ha l
  exact (e.accepted sel u ha).1

/-- The same cloud filter satisfies each template fixed at
each successful replica. -/
theorem templates {j : ℕ} (hj : u.success j) (b : ℕ) :
    ∀ᶠ a in u.cloud, (e.basePoint sel u, u.sample a) ∉
      e.cloud.T.fail (sel (u.index a)) j b :=
  (e.stage.T.eventually_ok u hj b).filter_mono u.free

/-- The selected embeddings of the receivers simultaneously
realize the requested records of this one packet. -/
theorem records (ν : Request (2 * f.π.a) d) :
    ((e.basePoint sel u).2.2.2 ν).comp (subq e.pkt.point.C.sample.s.L) ∈
      e.pkt.readings.event (e.basePoint sel u).2.1 (fun j => ν.exp j) :=
  e.pkt.record F.w d (e.valid sel u) ν

/-- The same tuple of inputs is close at every receiver,
without another choice of embedding or sample. -/
theorem close (ν : Request (2 * f.π.a) d) :
    let τ := ((e.basePoint sel u).2.2.2 ν).comp (subq e.pkt.point.C.sample.s.L)
    let v := r.closedTuple E i e.pkt.point.Z.B e.pkt.point.C.sample.s
    dist (τ ∘ v) (c.input o.I.u) ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8))) :=
  e.pkt.close F.w d (e.valid sel u) ν

end Level

end
end SectionConjecture.LogBound.RowAssembly
