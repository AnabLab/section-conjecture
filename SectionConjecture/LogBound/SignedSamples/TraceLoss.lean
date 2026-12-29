import SectionConjecture.LogBound.SignedSamples.TraceReadings
import SectionConjecture.LogBound.InternalSheets.Aligned

/-!
# The trace loss from the prescribed marked charts

Lemma 22.4 (trmean 239–323). For fixed outer variables, a working label
forces an embedding over the ground field. A single family of charts
reads all the negative terms on such a slice.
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

attribute [local instance] Slots.outer_prob

variable {h : ℕ} [NeZero h] {q : ℝ}
  (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

/-- The marked charts for each relevant restriction of the outer variables.
The embedding is forced by the one at infinity in the original draw. -/
def TraceSlices (slots : Slots v f.π.a) (region : Region f.π.a) (K L M : ℝ) : Prop :=
  ∀ᵐ x ∂slots.outerLaw R n,
    (∃ y : P.Label × UnitAddTorus (Fin f.π.a),
      slots.recover n (x, y) ∈ (traceReadings w P v lead internal).active) →
    ∀ a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
    a.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L) →
    Nonempty (InternalSheets.Slice region K L (units (P.two w) n j).R M
      (w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a)
      ((traceReadings w P v lead internal).pull fun y => slots.recover n (x, y)))

namespace TraceSlices

variable {w P v R lead internal} {slots : Slots v f.π.a} {region : Region f.π.a}
  {K L M : ℝ} (g : TraceSlices w P v R lead internal slots region K L M)

omit [NumberField f.π.F] in
include g in
/-- Off the ground embeddings every label is inactive. On each remaining
slice take the full continued atlas with its two permutations. -/
theorem witness : ScoredTrace.Witness w P v R (traceReadings w P v lead internal)
    slots region K L (units (P.two w) n j).R M := by
  filter_upwards [g] with x hx
  by_cases ha : ∃ y : P.Label × UnitAddTorus (Fin f.π.a),
      slots.recover n (x, y) ∈ (traceReadings w P v lead internal).active
  · obtain ⟨y, hy⟩ := ha
    have hxy := hy
    obtain ⟨a, he, _⟩ := hxy
    obtain ⟨s⟩ := hx ⟨y, hy⟩ a he
    exact Or.inr ⟨a, he, ⟨s.aligned (units (P.two w) n j).R_pos⟩⟩
  · exact Or.inl (.of_forall fun y hy => ha ⟨y, hy⟩)

/-- The registered entry of the H comparison, before choosing the
temperature of the matched internal term. -/
def loss (hM : 0 ≤ M) {Z : ℝ} (hZ : 0 ≤ Z) : Loss w P v R n where
  len := h
  readings := traceReadings w P v lead internal
  slots := slots
  region := region
  radius := (units (P.two w) n j).R
  K := K
  L := L
  bound := M
  nonneg := hM
  Z := Z
  factor := hZ
  witness := g.witness
  measurable := traceReadings_measurable w P v R lead internal

end TraceSlices
end
end SectionConjecture.LogBound.SignedSamples
