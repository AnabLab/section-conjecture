import SectionConjecture.LogBound.MarkedCatalogue.ArcFits
import SectionConjecture.LogBound.MarkedCatalogue.EntryGates
import SectionConjecture.LogBound.SignedSamples.Covered

/-!
# Four and five observations from the gates of one entry

Section 23.8, trchoice 321–360 and 407–421. Install the unsigned
gates at every label. In the H comparison take both negative
observations and their price from the same marked cover. The
pointwise estimate and the two suites use the very same weight.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCatalogue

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
open Flags SignedSamples RowAssembly PriceBounds

variable {w P v R} {h : ℕ} {M q A W₀ : ℝ}

/-- The set of unsigned gates at the different labels of one entry. -/
abbrev Blocks (w : Box f.π.A (2 * f.π.a) U₀) (P : Packet r E D B W t i w.q)
    (v : RowLaws.Parameters) (n j h : ℕ) (M : ℝ) :=
  P.Label → GateBlock (P.two w) n j h (v.ordinary + v.privateDim) M

/-- Common terms use these gates for both signs of the test. -/
def FourData.ofGates (b : Blocks w P v n j h M) (u : v.Λ) (hu : 1 ≤ v.weight u)
    (hq : |q| ≤ M) (hA : 0 < A) (W₀ : ℝ) :
    FourData w P v n j h ((units (P.two w) n j).R * q) W₀ where
  rows a := (b a).marked A W₀ hq
  u := u
  one := hu
  allowance := A
  fee _ := MarkedCatalogue.fee hA W₀

/-- One H entry, with the internal terms still to be evaluated.
The two sets of gates need not use the same variables. -/
structure ArcGates (w : Box f.π.A (2 * f.π.a) U₀) (P : Packet r E D B W t i w.q)
    (v : RowLaws.Parameters) (n j h : ℕ) (M q A : ℝ) where
  first : Blocks w P v n j h M
  second : Blocks w P v n j h M
  strike : |q| ≤ M
  pos : 0 < A
  u : v.Λ
  one : 1 ≤ v.weight u
  α : ℝ
  σ : ℝ
  admits : r.window.admits α σ
  count : ℝ
  large : 1 ≤ count
  rate : ℝ

namespace ArcGates

variable (g : ArcGates w P v n j h M q A)

/-- Lead forms before the choice of sign. -/
def lead (W₀ : ℝ) (a : P.Label) := (g.first a).marked A W₀ g.strike

/-- Matched internal forms with the same restoring factor. -/
def internal (W₀ : ℝ) (a : P.Label) := (g.second a).marked A W₀ g.strike

/-- Supply the four fee estimates once, before any sampling. -/
def entry (W₀ : ℝ) (T : Loss w P v R n) (ht : T.OnRows (g.lead W₀) (g.internal W₀))
    (hz : T.Z = normalization A W₀) :
    FiveData w P v R n j h ((units (P.two w) n j).R * q) W₀ where
  lead := g.lead W₀
  internal := g.internal W₀
  α := g.α
  σ := g.σ
  Z := normalization A W₀
  nonneg := zero_le_one.trans (one_normalization _ _)
  count := g.count
  one_le_count := g.large
  rate := g.rate
  loss := T
  loss_len := ht.2.1
  u := g.u
  one := g.one
  allowance := A
  fee_lead := fee g.pos W₀
  fee_forms _ := fee g.pos W₀
  fee_loss := by rw [hz]; exact fee g.pos W₀
  fee_internal _ := fee g.pos W₀

omit [NumberField f.π.F] in
theorem windows {env : Envelope} {L : ℝ} (hw : W₀ ≤ L * ((r.round.k i : ℝ) /
    (r.round.k i : ℝ) ^ g.σ) ^ 2) (hf : 5 * L ≤ A * env.F) :
    normalization A W₀ ≤ env.F * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ g.σ) ^ 2 := by
  obtain ⟨-, hs, h₁, h₂⟩ := (r.window.margins g.admits).1
  exact normalization_le P.size.le (hs.trans (h₁.trans h₂).le) g.pos hw hf

/-- The numerical estimates on the raw gates and the pointwise
term. No trace estimate is required here. -/
def Prices (W₀ : ℝ) (env : Envelope) (offset : ℝ) : Prop :=
  (∀ a, (g.lead W₀ a).CommonBudget env offset (ordinary r.window.toBand (r.round.k i))
    (RowCost.arch r.window.toBand (r.round.k i) g.α g.σ) g.σ) ∧
  g.count ≤ env.F ∧ 0 ≤ g.rate ∧
  g.rate ≤ env.C * (1 + Real.log (r.round.k i)) ^ env.degree ∧
  ∀ a, (g.internal W₀ a).CommonBudget env offset (commonHeight w P) (commonRate w P g.σ) g.σ

/-- One threshold for the comparison constant, independent of the
packet and replica. Install both negative terms even at early cloud
indices, carrying the price implication for later use. -/
theorem from_cover (w : Box f.π.A (2 * f.π.a) U₀) (r : Stages f C₁)
    (region : Region f.π.a) {C c₀ D₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀) (hD : 0 < D₀) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ i in atTop,
      ∀ (P : Packet r E D B W t i w.q) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)
        (slots : Slots v f.π.a) (n j h : ℕ) [NeZero h] (M q A W₀ : ℝ)
        (g : ArcGates w P v n j h M q A),
        Covered (R := R) (w := w) (g.lead W₀) (g.internal W₀) slots region (C * r.round.k i)
          (c₀ * (r.round.k i : ℝ) ^ g.σ) D₀ →
        ∀ (env : Envelope) (L : ℝ), C₀ ≤ env.C →
        W₀ ≤ L * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ g.σ) ^ 2 → 5 * L ≤ A * env.F →
        ∃ z : FiveData w P v R n j h ((units (P.two w) n j).R * q) W₀,
          z.lead = g.lead W₀ ∧ z.internal = g.internal W₀ ∧
          z.loss.OnRows z.lead z.internal ∧ z.α = g.α ∧ z.σ = g.σ ∧
          z.count = g.count ∧ z.rate = g.rate ∧ z.Z = normalization A W₀ ∧
          z.allowance = A ∧ z.u = g.u ∧
          ∀ offset, g.Prices W₀ env offset → z.ArcBudget env offset := by
  obtain ⟨C₀, h₀, hu⟩ := entries_of_cover (E := E) (D := D) (B := B) (W := W)
    (t := t) (w := w) r region hC hc hD
  refine ⟨C₀, h₀, ?_⟩
  filter_upwards [hu] with i hi P v R slots n j h hn M q A W₀ g hcov env L henv hw hf
  have hz := g.windows hw hf
  have hZ := zero_le_one.trans (one_normalization A W₀)
  obtain ⟨T, hT, he, hfit⟩ := hi P v R slots n j h _ (g.lead W₀) (g.internal W₀)
    g.α g.σ g.admits hcov env henv _ hZ hz
  refine ⟨g.entry W₀ T hT he, rfl, rfl, hT, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun offset h => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₁, ⟨zero_le_one.trans g.large, h₂, hZ, hz, h₃, h₄⟩, hfit, h₅⟩

end ArcGates
end
end SectionConjecture.LogBound.MarkedCatalogue
