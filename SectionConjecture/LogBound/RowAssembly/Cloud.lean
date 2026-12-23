import SectionConjecture.LogBound.RowAssembly.Tests

/-!
# Testing a whole list before phase selection

The test indices in §23.8 need no new independence. Only
the cutoffs in the cloud may depend on the replica.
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

/-- One fixed experiment at the closed point, with all mesh
levels for every replica. The deterministic conditions, the
exceptional sets and the tests are fixed before any choice
of limiting filter or allowed loss in the estimates. -/
structure Cloud (N : ℕ) where
  T : Templates (P.initial w d v R)
  keep : ℕ → ℕ → Prop
  exception : ∀ n, ℕ → Set ((P.initial w d v R).Point n)
  measurable : ∀ n j, MeasurableSet (exception n j)
  rows : ∀ n, ℕ → Fin N → Entry (P.draw w d v R n)

variable {N : ℕ} {w P d v R}
  (a : Cloud w P d v R N)

/-- Install the support conditions at the same time as the
numerical tests. -/
def Cloud.batch : Batch (P.initial w d v R) (2 * f.π.a) N w.q :=
  P.batch w d v R a.T a.keep a.exception a.measurable a.rows

/-- The catalogue on this experiment represents the prescribed
functions of the original joint point for all successful probes. -/
abbrev Cloud.Catalogue := Reports a.batch

variable [HasFullValueGroup] (pool : Fountain p)
  {δ C : ℝ} (h : Adequate r E t i δ)

/-- Check the estimates on the original list. For every entry
and every replica the bound must hold on a tail of a common
filter. One may choose the exponents separately for each test. -/
def Cloud.Caps (C : ℝ) : Prop :=
  ∃ L : Filter ℕ, L.NeBot ∧ L ≤ atTop ∧ a.T.Vanishes L ∧
    (∀ m, ∀ᶠ n in L, a.keep m n) ∧
    ∀ j, Tendsto (fun n => ((P.initial w d v R).product n).real (a.exception n j)) L (𝓝 0) ∧
      ∀ z, ∀ᶠ n in L, ∃ α σ : ℝ, ∃ ha : r.window.admits α σ,
        Bill w P d v R pool h ha C n j (a.rows n j z)

/-- Recover all the integrated estimates from the unaveraged
caps. The working event is priced later by the fixed box size. -/
theorem Cloud.rates (hδ : 0 < δ) (hc : a.Caps pool h C) :
    a.batch.stage.Rates r.window.toBand (r.round.k i) δ C := by
  obtain ⟨L, hL, ht, hT, hk, he⟩ := hc
  refine a.batch.rates L ht hT hk (fun j => (he j).1) (fun j z => ?_)
  filter_upwards [(he j).2 z] with n hn
  obtain ⟨_, _, ha, hb⟩ := hn
  exact hb.rate w P d v R hδ.le

omit [HasFullValueGroup] in
/-- Recover support and all of the bills at the original cloud
index, with the chosen angle, on the very same observation. -/
theorem Cloud.accepted (sel : ℕ → ℕ)
    (u : (a.batch.stage.T.retain sel).experiment.Outcome)
    {j b l : ℕ} (hu : u.ok j b l) :
    let M := a.batch.stage.T.retain sel
    let z := (M.pair u b, M.action.angle u.phase + l • M.action.v)
    let n := sel (u.index b)
    v.Good R n (P.Valid w d) z ∧ z ∉ a.exception n j ∧ ∀ e, (a.rows n j e).cost z < 1 :=
  P.success w d v R a.T a.keep a.exception a.measurable a.rows sel u hu

end
end SectionConjecture.LogBound.RowAssembly
