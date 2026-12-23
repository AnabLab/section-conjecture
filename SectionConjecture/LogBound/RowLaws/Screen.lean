import SectionConjecture.LogBound.JointPlan.Budget

/-!
# Imposing the actual simultaneous tests

Section 23.8, items 1–4. Use a measurable envelope before
selection. Outside it the original assertions hold pointwise,
including the exact support and embedding conditions.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open Sampling JointPlan

attribute [local instance] Model.space Model.prob Model.aux Model.markov
variable {B : Model} {h n b : ℕ}

/-- A list of numerical entries with an auxiliary validity
condition, imposed pointwise but free almost everywhere.
The exceptional set can depend on cloud index and replica. -/
structure TestList (w : JointPlan.Source B b h) (n : ℕ) where
  extra : B.Point b → Prop
  full : ∀ᵐ x ∂B.product b, extra x
  exception : Set (B.Point b)
  measurable : MeasurableSet exception
  entry : Fin n → Entry w

namespace TestList

variable {w : JointPlan.Source B b h} (u : TestList w n)

/-- Include every failure, including failures on null sets. -/
def reject : Set (B.Point b) :=
  {x | ¬u.extra x} ∪ u.exception ∪ ⋃ a, {x | 1 ≤ (u.entry a).cost x}

/-- A measurable majorant with precisely the same mass. -/
def bad := toMeasurable (B.product b) u.reject

/-- Success requires the actual unmodified predicates and costs. -/
theorem success {x : B.Point b} (hx : x ∉ u.bad) :
    u.extra x ∧ x ∉ u.exception ∧ ∀ a, (u.entry a).cost x < 1 := by
  have h : x ∉ u.reject := fun he => hx (subset_toMeasurable _ _ he)
  simpa only [reject, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
    not_or, not_not, not_exists, not_le, and_assoc] using h

/-- Before selection it suffices to cover failures up to a
null set. The dominance estimate guarantees measurability
in the completion without changing any row. -/
theorem cover : ∀ᵐ x ∂B.product b, x ∈ u.bad →
    x ∈ u.exception ∨ ∃ a, 1 ≤ (u.entry a).cost x := by
  have hm : NullMeasurableSet u.reject (B.product b) :=
    ((NullMeasurableSet.of_null (ae_iff.mp u.full)).union u.measurable.nullMeasurableSet).union
      (NullMeasurableSet.iUnion fun a =>
        nullMeasurableSet_le aemeasurable_const (u.entry a).price.estimate.1.aemeasurable)
  filter_upwards [u.full, hm.toMeasurable_ae_eq] with x hx he h
  have h' : x ∈ u.reject := Eq.mp he h
  simpa only [reject, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
    hx, not_true_eq_false, false_or] using h'

end TestList

/-- All the data at a fixed scale and depth, specified on the
initial sampling law. The model supplies only that law, with
its angles and labels. Its bad sets will be set from the lists. -/
structure Batch (B : Model) (h n q : ℕ) where
  draw : ∀ b, JointPlan.Source B b h
  width : ∀ b, (draw b).q = q
  lists : ∀ b, ℕ → TestList (draw b) n
  T : Templates B
  keep : ℕ → ℕ → Prop

namespace Batch

variable {q : ℕ} (u : Batch B h n q)

/-- Register every replica at the same time, preserving the
initial law of every sample. -/
def model : Model :=
  { B with
    bad := fun b j => (u.lists b j).bad
    measurable := fun _ _ => measurableSet_toMeasurable _ _ }

/-- The original source is unchanged. -/
def source (b : ℕ) : JointPlan.Source u.model b h :=
  { (u.draw b) with q := (u.draw b).q }

/-- The local law and projections are unchanged. -/
def channel (b : ℕ) (c : Channel (u.draw b)) : Channel (u.source b) :=
  { c with L := c.L }

/-- The cost is unchanged pointwise, on the whole sample space. -/
def entry (b : ℕ) (e : Entry (u.draw b)) : Entry (u.source b) :=
  { e with c := u.channel b e.c }

/-- Retain the original cloud and deterministic requirements. -/
def stage : Stage h n q where
  B := u.model
  T := { u.T with fail := u.T.fail }
  keep := u.keep
  draw := u.source
  width := u.width
  tests j b :=
    { exception := (u.lists b j).exception
      measurable := (u.lists b j).measurable
      entry := u.entry b ∘ (u.lists b j).entry
      cover := (u.lists b j).cover
      pass := fun _ hx => ((u.lists b j).success hx).2.2 }

/-- Only the estimates on the original tests are needed.
Extra conditions of full measure make no contribution. -/
theorem rates {band : Scales.Band} {k δ C : ℝ}
    (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop) (ht : u.T.Vanishes l)
    (hd : ∀ n, ∀ᶠ b in l, u.keep n b)
    (he : ∀ j, Tendsto (fun b => (B.product b).real (u.lists b j).exception) l (nhds 0))
    (hr : ∀ j a, ∀ᶠ b in l, ((u.lists b j).entry a).Rate band k δ C) :
    u.stage.Rates band k δ C :=
  ⟨l, inferInstance, hl, ht, hd, fun j => ⟨he j, hr j⟩⟩

/-- A point accepted for a replica satisfies the original
full-measure conditions at its actual private rotation. -/
theorem accepted (s : ℕ → ℕ) (r : (u.stage.T.retain s).experiment.Outcome)
    {j i q : ℕ} (hr : r.ok j i q) :
    let M := u.stage.T.retain s
    let z := (M.pair r i, M.action.angle r.phase + q • M.action.v)
    let t := u.lists (s (r.index i)) j
    t.extra z ∧ z ∉ t.exception ∧ ∀ a, (t.entry a).cost z < 1 :=
  (u.lists _ _).success (u.stage.T.original r hr)

end Batch

end
end SectionConjecture.LogBound.RowLaws
