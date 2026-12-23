import SectionConjecture.LogBound.CostedLists.Envelope

/-!
# Costs at a closed point

(11.1), (23.1)–(23.2) and §23.8. These tests refer to the
height of the same closed tuple at every accuracy.
-/

namespace SectionConjecture.LogBound.CostedLists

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

open PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open RowAssembly PriceBounds

variable (env : Envelope) (M : ℝ)

/-- The exact height charged by the marked alternative. Its
definition does not involve the adequacy exponent or a receiver. -/
def markedHeight : ℝ :=
  1 + Arith.affineHeight (r.closedTuple E i P.point.Z.B P.point.C.sample.s) +
    Real.log (r.round.k i)

/-- Common slope majorant before any choice of loss exponent. -/
def commonHeight : ℝ :=
  (r.round.k i : ℝ) ^ (2 * r.window.τ₁) * markedHeight w P +
    (r.round.k i : ℝ) ^ (6 * r.window.upper)

/-- The corresponding unconditioned numerical expression. -/
def commonRate (σ : ℝ) :=
  (r.round.k i : ℝ)⁻¹ + commonHeight w P / (r.round.k i : ℝ) ^ σ

/-- Each alternative is tested with the same height, depth and
format. The constant M can be fixed after the closed point. -/
def Common (σ : ℝ) (A : P.Label → Suite (P.two w) n j) : Prop :=
  ∀ z, PriceBounds.Bounded (A z) σ env.F env.C env.degree M
    (commonHeight w P) (commonRate w P σ)

/-- The arc tests at infinity do not involve the height of the
marked tuple. Only the ordinary, arc and ramp depths enter. -/
def ComplexArc (α σ : ℝ) (A : P.Label → Suite (P.two w) n j) : Prop :=
  ∀ z, PriceBounds.Bounded (A z) σ env.F env.C env.degree M
    (ordinary r.window.toBand (r.round.k i))
    (RowCost.arch r.window.toBand (r.round.k i) α σ)

variable {δ α σ : ℝ} (h : Adequate r E t i δ) (ha : r.window.admits α σ)

omit [NumberField f.π.F] in
/-- The marked height is literally the one used by the density
and common-row bounds, for all choices of loss. -/
theorem identical : markedHeight w P = (P.input h ha).H := rfl

end
end SectionConjecture.LogBound.CostedLists
