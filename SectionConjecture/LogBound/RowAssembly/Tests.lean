import SectionConjecture.LogBound.MarkedDraws.Rates
import SectionConjecture.LogBound.MarkedDraws.Minors
import SectionConjecture.LogBound.MarkedDraws.Payments

/-!
# Individual tests on the closed point

Equations (23.1)–(23.3), §17.3, Lemma 22.4 and §23.8.
Use one common extension of the valuation and the specific
marked packet at each scale.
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

variable {δ α σ C : ℝ} (h : Adequate r E t i δ)
  (ha : r.window.admits α σ)
open TraceRows
attribute [local instance] Minors.field Minors.number Minors.finite

/-- The possible tests in §23.8. Every cost is attached to an
entry of this experiment before the complex working event.
An unrelated ground embedding may contribute zero to the trace.
The threshold factors can depend on the marked alternative. -/
inductive Bill [HasFullValueGroup] (pool : Fountain p) (h : Adequate r E t i δ)
    (ha : r.window.admits α σ) (C : ℝ) (n j : ℕ) :
    Entry (P.draw w d v R n) → Prop where
  | common (A : P.Label → Suite (P.two w) n j) (g : ∀ a, ArchTest v (A a))
      (hg : ∀ a, (A a).Limit (Module.finrank ℚ f.π.F)
        (RowTests.base (P.input h ha)) (RowTests.factor r.window.toBand (r.round.k i) δ C)) :
      Bill pool h ha C n j (P.archRow w d v R A g).row
  | receiver (A : P.Label → Suite (P.two w) n j) (u : v.Λ)
      (ν : Request (2 * f.π.a) d) (g : ∀ a, FrostTest v (A a) pool u)
      (hu : v.weight u ≤ (r.round.k i : ℝ) ^ α)
      (hg : ∀ a, (A a).Limit 1 (RowTests.base (P.input h ha))
        (RowTests.factor r.window.toBand (r.round.k i) δ C)) :
      Bill pool h ha C n j (P.localRow w d v R A pool u ν g).row
  | arc (A : P.Label → Suite (P.two w) n j) (g : ∀ a, ArchTest v (A a))
      (hg : ∀ a, (A a).Limit (Module.finrank ℚ f.π.F)
        (RowCost.arch r.window.toBand (r.round.k i) α σ)
        (RowTests.factor r.window.toBand (r.round.k i) δ C)) :
      Bill pool h ha C n j (P.archRow w d v R A g).row
  | upper {Z N q G : ℝ} (hZ : 0 ≤ Z) (hN : 1 ≤ N)
      (hp : 0 ≤ RowMean.factor N * q)
      (hq : q ≤ G * RowCost.localBound r.window.toBand (r.round.k i) α σ)
      (hG : Z * RowMean.factor N * G ≤ RowTests.factor r.window.toBand (r.round.k i) δ C) :
      Bill pool h ha C n j (pointwise (P.draw w d v R n) hZ hp)
  | trace (φ : Arch v n P.Label → ℝ)
      (hi : Integrable φ (JointPlan.average (archLaw v R n)))
      (hp : ∀ᵐ x ∂JointPlan.average (archLaw v R n), 0 ≤ φ x)
      {Z : ℝ} (hZ : 0 ≤ Z) (slots : Slots v f.π.a) (region : Region f.π.a)
      {K L M A H c₀ : ℝ} (hc : P.Charted w v R φ slots region K L M)
      (ht : region.Controls P.point.T.D K L M A)
      (hM : 0 ≤ M) (hA : 0 ≤ A) (hc₀ : 0 < c₀) (hH : 0 ≤ H)
      (hK : K ≤ H * (r.round.k i)) (hL : c₀ * (r.round.k i : ℝ) ^ σ ≤ L)
      (hG : Module.finrank ℚ f.π.F * Z * (M * (A / c₀ * (1 + H))) ≤
        RowTests.factor r.window.toBand (r.round.k i) δ C) :
      Bill pool h ha C n j (P.traceRow w d v R φ hi hp hZ)
  | minors (H : P.Label → Minors) {A : ℝ} (hA : 0 ≤ A)
      (hh : ∀ a, ∑ j, Arith.height ((H a).val j) ≤
        A * (r.round.k i : ℝ) ^ (r.window.τ₁ / 2) * (P.input h ha).H)
      (hG : Module.finrank ℚ f.π.F * (2 * A) ≤
        RowTests.factor r.window.toBand (r.round.k i) δ C) :
      Bill pool h ha C n j (P.ordinaryRow w d v R H n)

variable [HasFullValueGroup] {pool : Fountain p} {h ha}

/-- The row estimate follows from the individual growth caps,
the analytic slices, the heights or the pointwise inequality.
In particular, no joint moment or estimate after conditioning
is required. -/
theorem Bill.rate {e : Entry (P.draw w d v R n)} (hδ : 0 ≤ δ)
    (he : Bill w P d v R pool h ha C n j e) :
    e.Rate r.window.toBand (r.round.k i) δ C := by
  cases he with
  | common A g hg => exact P.arch_common w d v R h ha A g hδ hg
  | receiver A u ν g hu hg => exact P.local_common w d v R h ha A pool u ν g hu hg
  | arc A g hg => exact P.arch_arc w d v R h ha A g hg
  | upper hZ hN hp hq hG =>
    exact pointwise_rate _ hZ hp (P.input h ha)
      (RowTests.Estimate.pointwise P.size.le hN hZ hq hG)
  | trace φ hi hp hZ slots region hc ht hM hA hc₀ hH hK hL hG =>
    exact P.trace_rate w d v R φ hi hp hZ slots region h ha hc ht hM hA hc₀ hH hK hL hG
  | minors H hA hh hG => exact P.ordinary_rate w d v R H h ha hA hh hG

end
end SectionConjecture.LogBound.RowAssembly
