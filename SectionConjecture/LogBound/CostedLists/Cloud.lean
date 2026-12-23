import SectionConjecture.LogBound.CostedLists.Charge
import SectionConjecture.LogBound.RowAssembly.Cloud

/-!
# Tests on a single cloud

The small loss only enters after the cloud and its tests have been fixed.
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

variable [HasFullValueGroup] {w P d v R} {N : ℕ} {δ : ℝ}
  (a : Cloud w P d v R N) (pool : Fountain p) (env : Envelope)

/-- Individual coefficient and geometric checks, on the original
cloud filter. The offset may depend on the scale, the replica and
the test, but must be fixed before the mesh gets finer. -/
def Checks : Prop :=
  ∃ L : Filter ℕ, L.NeBot ∧ L ≤ atTop ∧ a.T.Vanishes L ∧
    (∀ m, ∀ᶠ n in L, a.keep m n) ∧
    ∀ j, Tendsto (fun n => ((P.initial w d v R).product n).real (a.exception n j)) L (𝓝 0) ∧
      ∀ z, ∃ M : ℝ, ∀ᶠ n in L, ∃ α σ : ℝ, r.window.admits α σ ∧
        Priced w P d v R pool env M α σ n j (a.rows n j z)

/-- The upper bounds before averaging, on the same filter
used for the support and the exceptional sets. -/
theorem caps (h : Adequate r E t i δ) (hF : (Module.finrank ℚ f.π.F : ℝ) ≤ env.F)
    (hr : env.Ready r.window.toBand (r.round.k i) δ) (hc : Checks a pool env) :
    a.Caps pool h env.cost := by
  obtain ⟨L, hL, ht, hT, hk, he⟩ := hc
  refine ⟨L, hL, ht, hT, hk, fun j => ⟨(he j).1, fun z => ?_⟩⟩
  obtain ⟨M, hm⟩ := (he j).2 z
  filter_upwards [hm, ht (PriceBounds.fixed (P.two w) M)] with n hn hf
  obtain ⟨α, σ, ha, hp⟩ := hn
  exact ⟨α, σ, ha, hp.bill w P d v R h ha hF hr (hf j)⟩

end
end SectionConjecture.LogBound.CostedLists
