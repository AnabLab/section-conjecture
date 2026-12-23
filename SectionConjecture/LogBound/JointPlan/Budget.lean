import SectionConjecture.LogBound.JointPlan.Projections
import SectionConjecture.LogBound.Planning.Protocol

/-!
# Testing the fixed list on the common draw

Section 23.8. The draw, entries, exception sets and prices
are independent of the loss used in the scale estimates.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open Sampling Construction
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open OAI.NumberTheory.Transcendence.VolumeComparison
open Flags Planning
attribute [local instance] Draw.finite Draw.inhabited Draw.space Draw.prob Draw.base Draw.complex
attribute [local instance] Observation.space Observation.prob Observation.component

variable {B : Model} {b h j n : ℕ} {w : Source B b h}
  {band : Scales.Band} {k u C : ℝ}

/-- The numerical test and its projection on the unselected law.
A preliminary finite bound gives integrability even for the
part of the cloud before the asymptotic estimates apply. -/
structure Entry (w : Source B b h) where
  c : Channel w
  f : c.observe.X → ℝ
  integrable : Integrable f c.observe.law
  positive : ∀ᵐ x ∂c.observe.law, 0 ≤ f x
  factor : ℝ
  scale : 0 ≤ factor

/-- Actual value tested in the joint sample. -/
def Entry.cost (e : Entry w) (x : B.Point b) := e.factor * e.f (e.c.observe.see x)

/-- Attach the price of conditioning without changing a single
sample point or the value tested at that point. -/
def Entry.price (e : Entry w) : Price B b where
  X := e.c.observe.X
  μ := e.c.observe.law
  obs := e.c.observe.see
  measurable := e.c.observe.measurable
  loss := boxCost h w.q * e.c.L
  nonneg := mul_nonneg (by unfold boxCost; positivity) e.c.nonneg
  sample := e.c.observe.condition
  error := e.f
  integrable := e.integrable
  positive := e.positive
  factor := e.factor
  scale := e.scale

/-- Estimates (23.1)–(23.3), the trace or the minor bound, before
the fixed cost of the complex working event. -/
def Entry.Rate (e : Entry w) (band : Scales.Band) (k u C : ℝ) : Prop :=
  ∃ (x : RowCost.Input band k u) (q : ℝ),
    Fund e.c.observe.law e.f q ∧ RowTests.Estimate x C e.c.L (e.factor * q)

/-- Pay the fixed factor for the complex condition only after
integrating. In particular this applies to the trace entry. -/
theorem Entry.bounded {e : Entry w} (he : e.Rate band k u C) :
    Bounded e.price band k u (boxCost h w.q * C) := by
  obtain ⟨x, q, hf, t, d, hd, hl, hb⟩ := he
  have hc : 0 ≤ boxCost h w.q := by unfold boxCost; positivity
  refine ⟨x, q, hf, t, boxCost h w.q * d, mul_nonneg hc hd, ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hc
  · rw [mul_assoc, RowTests.factor, mul_assoc (boxCost h w.q) C,
      mul_assoc (boxCost h w.q) _ (RowTests.part x t)]
    exact mul_le_mul_of_nonneg_left hb hc

/-- All tests use the same draw. A zero-measure failure may be
included in the bad set and every test passes pointwise outside it. -/
structure ListAt (w : Source B b h) (n j : ℕ) where
  exception : Set (B.Point b)
  measurable : MeasurableSet exception
  entry : Fin n → Entry w
  cover : ∀ᵐ x ∂B.product b, x ∈ B.bad b j →
    x ∈ exception ∨ ∃ i, 1 ≤ (entry i).cost x
  pass : ∀ x, x ∉ B.bad b j → ∀ i, (entry i).cost x < 1

/-- Convert the actual entries into the list used for selection. -/
def ListAt.tests (a : ListAt w n j) : Tests B n j b where
  exceptional := a.exception
  measurable := a.measurable
  price i := (a.entry i).price
  cover := a.cover
  pass := a.pass

/-- One experiment for all replicas, with a common box size
for this list depth. -/
structure Stage (h n q : ℕ) where
  B : Model
  T : Templates B
  keep : ℕ → ℕ → Prop
  draw : ∀ b, Source B b h
  width : ∀ b, (draw b).q = q
  tests : ∀ j b, ListAt (draw b) n j

variable {q : ℕ} (a : Stage h n q)

/-- The ordinary and arithmetic parameters of a stage. -/
def Stage.setup : Setup n where
  B := a.B
  T := a.T
  keep := a.keep
  tests j b := (a.tests j b).tests

/-- Only the original marginal bounds have to be checked on
each fixed list. The cloud cutoff may depend on the replica. -/
def Stage.Rates (band : Scales.Band) (k u C : ℝ) : Prop :=
  ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ a.T.Vanishes l ∧
    (∀ n, ∀ᶠ b in l, a.keep n b) ∧ ∀ j,
    Tendsto (fun b => (a.B.product b).real (a.tests j b).exception) l (𝓝 0) ∧
    ∀ e, ∀ᶠ b in l, ((a.tests j b).entry e).Rate band k u C

/-- The event used in the arithmetic experiment is the one
defining the original list, including all null failures. -/
theorem Stage.prepared (hb : a.Rates band k u C) :
    a.setup.Prepared band k u (boxCost h q * C) := by
  obtain ⟨l, hl, ht, hT, hd, hf⟩ := hb
  refine ⟨l, hl, ht, hT, hd, fun j => ⟨(hf j).1, fun e => ?_⟩⟩
  filter_upwards [(hf j).2 e] with b he
  have hh := Entry.bounded (e := (a.tests j b).entry e) he
  rw [a.width] at hh
  exact hh

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {x : Scales.Rounded K α W}

/-- All the draws are specified before choosing the tradeoff
between the depth, allowances and cloud subsequences. -/
structure Series (band : Scales.Band) (x : Scales.Rounded K α W) (h : ℕ) where
  count : ℕ → ℕ
  q : ℕ → ℕ
  C : ℕ → ℝ
  positive : ∀ m, 0 ≤ C m
  stage : ∀ (_i m : ℕ), Stage h (count m) (q m)
  allowed : ℕ → ℕ → Prop
  rates : ∀ (m : ℕ) (u : ℝ), 0 < u → ∀ᶠ i in atTop, allowed i m ∧
    (stage i m).Rates band (x.k i) u (C m)

/-- The original series defines all the data and the row
allowances needed to select the arithmetic experiment. -/
def Series.protocol (v : Series band x h) : Protocol band x where
  count := v.count
  C m := boxCost h (v.q m) * v.C m
  positive m := mul_nonneg (by unfold boxCost; positivity) (v.positive m)
  setup i m := (v.stage i m).setup
  allowed := v.allowed
  bounds m u hu := (v.rates m u hu).mono fun i hi => ⟨hi.1, (v.stage i m).prepared hi.2⟩

end
end SectionConjecture.LogBound.JointPlan
