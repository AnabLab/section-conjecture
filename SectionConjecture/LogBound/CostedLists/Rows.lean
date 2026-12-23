import SectionConjecture.LogBound.CostedLists.Heights

/-!
# The finite list of tests before selecting a loss

§17.3, Lemma 22.4 and §23.4–8. State the coefficient bounds
on the original draw, including the positive arc payment on a
constant channel.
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

open TraceRows
attribute [local instance] Minors.field Minors.number Minors.finite

/-- The four volume comparisons and two scalar tests on a single
unconditioned draw. Every hypothesis is independent of the later
loss in the Kummer bounds. In the common rows all alternatives
see the same point. The trace and the minors use their own tests. -/
inductive Priced [HasFullValueGroup] (pool : Fountain p) (env : Envelope)
    (M α σ : ℝ) (n j : ℕ) : Entry (P.draw w d v R n) → Prop where
  | common (A : P.Label → Suite (P.two w) n j) (g : ∀ z, ArchTest v (A z))
      (hg : Common w P env M σ A) :
      Priced pool env M α σ n j (P.archRow w d v R A g).row
  | receiver (A : P.Label → Suite (P.two w) n j) (u : v.Λ)
      (ν : Request (2 * f.π.a) d) (g : ∀ z, FrostTest v (A z) pool u)
      (hu : v.weight u ≤ (r.round.k i : ℝ) ^ α)
      (hg : Common w P env M σ A) :
      Priced pool env M α σ n j (P.localRow w d v R A pool u ν g).row
  | arc (A : P.Label → Suite (P.two w) n j) (g : ∀ z, ArchTest v (A z))
      (hg : ComplexArc w P env M α σ A) :
      Priced pool env M α σ n j (P.archRow w d v R A g).row
  | upper {Z N G₀ : ℝ}
      (hs : Size (r.round.k i) σ env.F env.C env.degree N Z G₀) (hn : 1 ≤ N) :
      Priced pool env M α σ n j
        (pointwise (P.draw w d v R n) hs.threshold
          (specialized_nonneg r.window.toBand (Nat.cast_nonneg (r.round.k i)) hn α σ G₀))
  | trace (φ : Arch v n P.Label → ℝ)
      (hi : Integrable φ (JointPlan.average (archLaw v R n)))
      (hp : ∀ᵐ x ∂JointPlan.average (archLaw v R n), 0 ≤ φ x)
      {Z : ℝ} (hZ : 0 ≤ Z) (slots : Slots v f.π.a) (region : Region f.π.a)
      {K L U A H c₀ : ℝ} (hc : P.Charted w v R φ slots region K L U)
      (ht : region.Controls P.point.T.D K L U A)
      (hm : 0 ≤ U) (hA : 0 ≤ A) (hc₀ : 0 < c₀) (hH : 0 ≤ H)
      (hK : K ≤ H * (r.round.k i)) (hL : c₀ * (r.round.k i : ℝ) ^ σ ≤ L)
      (hG : env.Scalar (r.round.k i) σ
        (Module.finrank ℚ f.π.F * Z * (U * (A / c₀ * (1 + H))))) :
      Priced pool env M α σ n j (P.traceRow w d v R φ hi hp hZ)
  | minors (H : P.Label → Minors) {A : ℝ} (hA : 0 ≤ A)
      (hh : ∀ z, ∑ l, Arith.height ((H z).val l) ≤
        A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2) * markedHeight w P)
      (hG : env.Scalar (r.round.k i) σ (Module.finrank ℚ f.π.F * (2 * A))) :
      Priced pool env M α σ n j (P.ordinaryRow w d v R H n)

end
end SectionConjecture.LogBound.CostedLists
