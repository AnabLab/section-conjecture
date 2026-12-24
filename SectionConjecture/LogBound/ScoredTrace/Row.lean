import SectionConjecture.LogBound.ScoredTrace.Fee
import SectionConjecture.LogBound.ScoredTrace.Witness
import SectionConjecture.LogBound.CostedLists.Rows
import SectionConjecture.LogBound.MarkedDraws.Payments

/-!
# Pay the trace term at the selected point

Lemma 22.4 and §23.8. The signed internal comparison on the same sample.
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

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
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

open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
variable {Z : ℝ} (H : Witness w P v R Y s₀ region K L R₀ M)
  (hm : 0 ≤ M) (he : AEStronglyMeasurable (Y.loss R₀) (average (archLaw v R n)))
  (hz : 0 ≤ Z)

/-- The actual test on the original sample. Its price is the
window and multiplicity factor Z. -/
def row : Entry (P.draw w d v R n) :=
  P.traceRow w d v R (Y.loss R₀) (H.integrable hm he) (.of_forall (Y.nonneg R₀)) hz

/-- The fixed coefficient of the trace and the maximum window
factor suffice to price the internal row of the actual joint list. -/
theorem priced [HasFullValueGroup] (pool : Fountain p) (e : Envelope)
    (offset α σ : ℝ) (j : ℕ) {c₀ C A : ℝ}
    (ht : region.Controls P.point.T.D K L M A) (ha : 0 ≤ A)
    (hc : 0 < c₀) (hC : 0 ≤ C)
    (hK : K ≤ C * (r.round.k i)) (hL : c₀ * (r.round.k i : ℝ) ^ σ ≤ L)
    (hw : Z ≤ e.F * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ σ) ^ 2)
    (h : Module.finrank ℚ f.π.F * (M * (A / c₀ * (1 + C))) ≤ e.C ^ 2) :
    Priced w P d v R pool e offset α σ n j
      (row w P d v R Y s₀ region H hm he hz) :=
  Priced.trace _ _ _ hz s₀ region H.charted ht hm ha hc hC hK hL
    (scalar e P.size.le hz hw h)

variable {N : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

/-- Pay the signed loss at a retained point from this exact
entry. Activity is checked at the original angles and marking. -/
theorem paid (t : Fin N) (ht : rows t = row w P d v R Y s₀ region H hm he hz)
    (hw : 5 * W₀ ≤ A * Z) (hW : 0 < W₀)
    (h : P.atArch w d v z ∈ Y.active) :
    Paid rows z W₀ A
      (max (score R₀ (Y.arc (P.atArch w d v z)) - score R₀ (Y.common (P.atArch w d v z))) 0) :=
  P.pay_trace w d v R rows z (Y.loss R₀) (H.integrable hm he) (.of_forall (Y.nonneg R₀))
    hz t ht hw hW _ _ R₀ (Y.at_work h).symm.le

end
end SectionConjecture.LogBound.ScoredTrace
