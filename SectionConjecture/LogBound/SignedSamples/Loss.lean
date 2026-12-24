import SectionConjecture.LogBound.SignedSamples.Numbering
import SectionConjecture.LogBound.ScoredTrace.Row

/-!
# The signed trace in a finite sample

Lemma 22.4 and (23.3). Use full sheet correspondences on both sides.
-/

namespace SectionConjecture.LogBound.SignedSamples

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
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags
variable {N h : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

/-- The trace row on the marked sample. The family used to
control the observations can vary with the outer variables. -/
structure Loss (n : ℕ) where
  len : ℕ
  [pos : NeZero len]
  readings : ScoredTrace.Readings (Arch v n P.Label) len
  slots : Slots v f.π.a
  region : Region f.π.a
  radius : ℝ
  K : ℝ
  L : ℝ
  bound : ℝ
  nonneg : 0 ≤ bound
  Z : ℝ
  factor : 0 ≤ Z
  witness : ScoredTrace.Witness w P v R readings slots region K L radius bound
  measurable : AEStronglyMeasurable (readings.loss radius) (average (archLaw v R n))

namespace Loss

attribute [local instance] pos
variable {w P v R} (T : Loss w P v R n)

/-- The trace entry on the original cloud draw. -/
def row : Entry (P.draw w d v R n) :=
  ScoredTrace.row w P d v R T.readings T.slots T.region T.witness T.nonneg T.measurable T.factor

/-- Numerical conditions on a fixed region, exponent and budget. -/
def Fits (e : Envelope) (σ : ℝ) : Prop :=
  ∃ c₀ C A : ℝ, T.region.Controls P.point.T.D T.K T.L T.bound A ∧ 0 ≤ A ∧
    0 < c₀ ∧ 0 ≤ C ∧ T.K ≤ C * (r.round.k i) ∧ c₀ * (r.round.k i : ℝ) ^ σ ≤ T.L ∧
    T.Z ≤ e.F * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ σ) ^ 2 ∧
    Module.finrank ℚ f.π.F * (T.bound * (A / c₀ * (1 + C))) ≤ e.C ^ 2

/-- The original trace estimate is charged in the same budget. -/
theorem priced [HasFullValueGroup] (pool : Fountain p) (M α : ℝ) (j : ℕ)
    {e : Envelope} {σ : ℝ} (hf : T.Fits e σ) :
    CostedLists.Priced w P d v R pool e M α σ n j (T.row d) := by
  obtain ⟨_, _, _, ht, ha, hc, hC, hK, hL, hw, h⟩ := hf
  exact ScoredTrace.priced w P d v R T.readings T.slots T.region T.witness T.nonneg
    T.measurable T.factor pool e M α σ j ht ha hc hC hK hL hw h

/-- Both internal terms are read at the same marked point.
Their order determines the sign of the loss. -/
def Reads (Rc : ℝ) (x y : Fin h → ℝ) : Prop :=
  let a := P.atArch w d v z
  a ∈ T.readings.active ∧ Same Rc T.radius x (T.readings.arc a) ∧
    Same Rc T.radius y (T.readings.common a)

/-- Charge the positive part of the difference, with arbitrary
renumberings of each entire list. -/
theorem paid {Rc : ℝ} {x y : Fin h → ℝ} (hh : T.Reads d z Rc x y)
    (t : Fin N) (ht : rows t = T.row d)
    (hW : 0 < W₀) (hw : 5 * W₀ ≤ A * T.Z) :
    Paid rows z W₀ A (max (score Rc x - score Rc y) 0) := by
  obtain ⟨ha, hx, hy⟩ := hh
  rw [hx.mean, hy.mean]
  exact ScoredTrace.paid w P d v R T.readings T.slots T.region T.witness T.nonneg
    T.measurable T.factor rows z t ht hw hW ha

end Loss

end
end SectionConjecture.LogBound.SignedSamples
