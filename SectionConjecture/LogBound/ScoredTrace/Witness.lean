import SectionConjecture.LogBound.ScoredTrace.Charts
import SectionConjecture.LogBound.ScoredTrace.Integrable
import SectionConjecture.LogBound.MarkedDraws.Trace

/-!
# The marked trace on the original law

Lemma 22.4 and §23.8. Integrate before conditioning on success.
-/

namespace SectionConjecture.LogBound.ScoredTrace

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

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws

open PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

attribute [local instance] Slots.outer_prob
variable {h : ℕ} [NeZero h] {R₀ K L M : ℝ}
  (Y : Readings (Arch v n P.Label) h) (s₀ : Slots v f.π.a) (region : Region f.π.a)

/-- Geometry on each slice of the marked sample. When the
ground condition fails there can be no active pair. Otherwise
all active readings use the actual marked embedding and shift. -/
def Witness (K L R₀ M : ℝ) : Prop :=
  ∀ᵐ x ∂s₀.outerLaw R n,
    (∀ᵐ y ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
      s₀.recover n (x, y) ∉ Y.active) ∨
    ∃ a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
      a.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L) ∧
      Nonempty (Aligned region K L R₀ M
        (w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a)
        (Y.pull fun y => s₀.recover n (x, y)))

variable {w P v R Y s₀ region}

namespace Witness

variable (H : Witness w P v R Y s₀ region K L R₀ M)

include H

/-- The associated trace charts use the same two means, even
though the numberings in the two representatives may differ. -/
theorem charted : P.Charted w v R (Y.loss R₀) s₀ region K L M := by
  filter_upwards [H] with x hx
  rcases hx with h | ⟨a, ha, ⟨q⟩⟩
  · exact Or.inl (h.mono fun _ h' => Y.off h')
  refine Or.inr ⟨a, ha, ?_⟩
  have he := funext (Y.pull_loss R₀ fun y : P.Label × UnitAddTorus (Fin f.π.a) =>
    s₀.recover n (x, y))
  exact he ▸ Nonempty.intro q.charts

/-- Integrate on the original law. Only the scalar loss must be
measurable. Coordinatewise measurability suffices by
`Readings.measurable`. -/
theorem integrable (hM : 0 ≤ M)
    (he : AEStronglyMeasurable (Y.loss R₀) (average (archLaw v R n))) :
    Integrable (Y.loss R₀) (average (archLaw v R n)) := by
  apply ScoredTrace.integrable (s₀.recover_law R n) he (C := 2 * M)
  filter_upwards [H] with x hx
  rcases hx with h | ⟨_, _, ⟨q⟩⟩
  · filter_upwards [h] with y hy
    rw [Y.off hy, norm_zero]
    positivity
  filter_upwards [q.norm_bound hM] with y hy
  rw [Y.pull_loss] at hy
  exact hy

end Witness

end
end SectionConjecture.LogBound.ScoredTrace
