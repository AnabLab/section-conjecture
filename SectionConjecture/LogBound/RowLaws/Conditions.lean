import SectionConjecture.LogBound.RowLaws.Support

/-!
# Embedding and support conditions on a retained point

Section 23.8, items 1–4. The support condition applies on
an arbitrary joint base distribution.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes Sampling

attribute [local instance] Parameters.finite Model.space Model.prob Model.aux Model.markov

attribute [local instance] Auxiliary.angle Auxiliary.prob

namespace Parameters

variable (c : Parameters) {p : ℕ} [Fact p.Prime]
  {I : Type} [MeasurableSpace I] {J : Type} [Fintype J]
  (r : Roof qbar Set.univ) (b : ℕ)
  (valid : I × JointSampling.Arch × (J → JointSampling.Receive p) → Prop)

/-- Simultaneous support with the original condition on the
marked embeddings. There is no condition on the private angle. -/
def Good (z : c.Point p I J b) : Prop :=
  valid z.1.1.2 ∧
    decode _ z.1.2.1 ∈ ((r.sheet _ (VolumeComparison.tick_pos b)).law none trivial
      z.1.1.2.2.1).support ∧
    ∀ j a, decode _ (z.1.2.2 j a) ∈ ((r.sheet _ (c.charge_pos b a)).law
      (JointSampling.prime p) trivial (z.1.1.2.2.2 j)).support

omit [MeasurableSpace I] [Fintype J] in
/-- At such a point the same global profile bounds all of the
local prices, simultaneously for all layouts and matrices. -/
theorem bounds {z : c.Point p I J b} (hz : c.Good r b valid z) :
    PriceBounds r.bench none z.1.1.2.2.1 (decode _ z.1.2.1) ∧
    ∀ j a, PriceBounds r.bench (JointSampling.prime p) (z.1.1.2.2.2 j)
      (decode _ (z.1.2.2 j a)) :=
  ⟨((r.sheet _ (VolumeComparison.tick_pos b)).kind _ trivial _).perks _ hz.2.1,
    fun j a => ((r.sheet _ (c.charge_pos b a)).kind _ trivial _).perks _ (hz.2.2 j a)⟩

variable (bad : ∀ b : ℕ, ℕ → Set (c.Point p I J b)) (hm : ∀ b j, MeasurableSet (bad b j))

/-- Transfer an almost sure property of the marked tuple to
the original experiment with all temperatures and angles. -/
theorem good (ν : Measure (I × JointSampling.Arch × (J → JointSampling.Receive p)))
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, valid x) :
    ∀ᵐ z ∂((c.auxiliary p I J r bad hm).experiment ν).product b, c.Good r b valid z := by
  let M := (c.auxiliary p I J r bad hm).experiment ν
  have hx : MeasurePreserving Prod.snd M.μ ν :=
    measurePreserving_snd (μ := law c.ordinary)
  have hk := JointPlan.extend_base M.μ (M.κ b) (law M.d)
  have hf : MeasurePreserving Prod.fst (M.product b) (M.μ ⊗ₘ M.κ b) := measurePreserving_fst
  refine Filter.Eventually.and ((hx.comp hk).quasiMeasurePreserving.tendsto_ae.eventually hν) ?_
  exact hf.quasiMeasurePreserving.tendsto_ae.eventually
    (c.in_support r bad hm ((law c.ordinary).prod ν) b)

end Parameters

end
end SectionConjecture.LogBound.RowLaws
