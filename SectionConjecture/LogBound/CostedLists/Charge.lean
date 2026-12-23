import SectionConjecture.LogBound.CostedLists.Rows

/-!
# Charge the six individual tests

Use the bounds of §23 before applying the common sampling law.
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

variable [HasFullValueGroup] {pool : Fountain p} {env : Envelope} {M α σ δ : ℝ}
  {row : Entry (P.draw w d v R n)}

/-- Sections 23.2–23.8. For each of the six tests, pay the
growing costs at the common scale cutoff and the fixed costs
at the cloud cutoff. Neither cutoff changes the row. -/
theorem Priced.bill (h : Adequate r E t i δ) (ha : r.window.admits α σ)
    (hF : (Module.finrank ℚ f.π.F : ℝ) ≤ env.F)
    (hr : env.Ready r.window.toBand (r.round.k i) δ)
    (hf : tick n * M ≤ (r.round.k i : ℝ)⁻¹ * signal (r.round.k i) j)
    (hh : Priced w P d v R pool env M α σ n j row) :
    Bill w P d v R pool h ha env.cost n j row := by
  cases hh with
  | common A g hg => exact PriceBounds.commonArch w P d v R h ha pool hr hf hF A g hg
  | receiver A u ν g hu hg =>
    exact PriceBounds.commonReceiver w P d v R h ha pool hr hf A u ν g hu env.one hg
  | arc A g hg => exact PriceBounds.arcArch w P d v R h ha pool hr hf hF A g hg
  | upper hs hn => exact PriceBounds.arcReceiver w P d v R h ha pool hr hs hn
  | trace φ hi hp hZ slots region hc ht hM hA hc₀ hH hK hL hG =>
    exact .trace φ hi hp hZ slots region hc ht hM hA hc₀ hH hK hL (hG.le (P.two w) hr ha)
  | minors H hA hh hG =>
    exact .minors H hA hh (hG.le (P.two w) hr ha)

end
end SectionConjecture.LogBound.CostedLists
