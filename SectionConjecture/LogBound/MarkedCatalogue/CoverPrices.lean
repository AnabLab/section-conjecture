import SectionConjecture.LogBound.MarkedCatalogue.GateEntries

/-!
# Uniform installation of the two negative readings

Proof-PrescribedRows §§1 and 3, trchoice 407–421. Choose the geometric
bounds before the packet. The growth envelope may be enlarged after
choosing these bounds. Keep the gates and the original program price
at every entry, even before the cloud tail on which the price fits.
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

/-- Bounds for the complex trace estimate at one working open. -/
structure TraceBounds (a : ℕ) where
  region : Region a
  upper : ℝ
  lower : ℝ
  cost : ℝ
  hu : 0 < upper
  hl : 0 < lower
  hc : 0 < cost

namespace ArcGates

variable (g : ArcGates w P v n j h M q A)

/-- The geometric inputs do not mention the loss or its price.
The number of windows is estimated at the exponent of this entry. -/
def Supported (R : Roof qbar Set.univ) (b : TraceBounds f.π.a) (W₀ : ℝ)
    (env : Envelope) : Prop :=
  (∃ slots : TraceRows.Slots v f.π.a, Covered (w := w) (R := R)
    (g.lead W₀) (g.internal W₀) slots b.region (b.upper * r.round.k i)
      (b.lower * (r.round.k i : ℝ) ^ g.σ) b.cost) ∧
  ∃ L : ℝ, W₀ ≤ L * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ g.σ) ^ 2 ∧
    5 * L ≤ A * env.F

/-- The original gates and normalization are retained when the two
negative observations are supplied from the complex trace. -/
structure Installed (R : Roof qbar Set.univ) (W₀ : ℝ) (env : Envelope) where
  entry : FiveData w P v R n j h ((units (P.two w) n j).R * q) W₀
  lead : entry.lead = g.lead W₀
  internal : entry.internal = g.internal W₀
  trace : entry.loss.OnRows entry.lead entry.internal
  alpha : entry.α = g.α
  sigma : entry.σ = g.σ
  count : entry.count = g.count
  rate : entry.rate = g.rate
  normalization_eq : entry.Z = normalization A W₀
  allowance : entry.allowance = A
  mode : entry.u = g.u
  price : ∀ offset, g.Prices W₀ env offset → entry.ArcBudget env offset

end ArcGates

namespace TraceBounds

variable (b : TraceBounds f.π.a)

/-- One lower bound for the envelope works for all entries,
including every cloud length and replica. -/
def Ready (w : Box f.π.A (2 * f.π.a) U₀) (r : Stages f C₁)
    (E : IntermediateField f.π.F ℂ_[p]) {l : o.Charts f.π.toProjector}
    {s : l.Multiple} (D : s.Ring c) (B : Disk l.T ℂ_[p]) (W : Set (D.S → ℂ_[p]))
    (t i : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (P : Packet r E D B W t i w.q) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)
    (n j h : ℕ) [NeZero h] (M q A W₀ : ℝ) (g : ArcGates w P v n j h M q A) (env : Envelope),
    C₀ ≤ env.C → g.Supported R b W₀ env → Nonempty (g.Installed R W₀ env)

theorem eventually_ready (w : Box f.π.A (2 * f.π.a) U₀) (r : Stages f C₁)
    (t : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ i in atTop, b.Ready w r E D B W t i C₀ := by
  obtain ⟨C₀, h₀, ht⟩ := ArcGates.from_cover (E := E) (D := D) (B := B) (W := W)
    (t := t) w r b.region b.hu b.hl b.hc
  refine ⟨C₀, h₀, ?_⟩
  filter_upwards [ht] with i hi P v R n j h hn M q A W₀ g env henv hcov
  obtain ⟨⟨slots, hs⟩, L, hw, hf⟩ := hcov
  obtain ⟨z, hl, hu, hz, ha, hh, hc, hr, he, hA, hm, hp⟩ :=
    hi P v R slots n j h M q A W₀ g hs env L henv hw hf
  exact ⟨⟨z, hl, hu, hz, ha, hh, hc, hr, he, hA, hm, hp⟩⟩

end TraceBounds
end
end SectionConjecture.LogBound.MarkedCatalogue
