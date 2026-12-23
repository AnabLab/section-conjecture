import SectionConjecture.LogBound.Sampling.Plan
import SectionConjecture.LogBound.Construction.Conditioning

/-!
# Row estimates before choosing the survey

Equations (23.1)–(23.3), Lemma 22.4 (`lem:fixed5`) and §23.8.
The conditioned experiment is joint. The place and the density loss
can depend on the individual row. In particular the exceptional mass
and errors tending to zero in the cloud limit can depend on the replica.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open MeasureTheory Sampling Flags
open scoped ENNReal
attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {B : Model} {n b j : ℕ} {l : Filter ℕ}

/-- One nonnegative error on its original law, before conditioning.
For a signed row the positive part has already been taken *after*
the mean over all windows, markings and lifts. The multiplier pays
for the prescribed threshold and conversion to signal units. -/
structure Price (B : Model) (b : ℕ) where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  obs : B.Point b → X
  measurable : Measurable obs
  loss : ℝ
  nonneg : 0 ≤ loss
  sample : Conditioning μ ((B.product b).map obs) loss
  error : X → ℝ
  integrable : Integrable error μ
  positive : ∀ᵐ x ∂μ, 0 ≤ error x
  factor : ℝ
  scale : 0 ≤ factor

attribute [local instance] Price.meas Price.prob

/-- One entry of the Markov list on the actual sample. -/
def Price.cost (c : Price B b) (x : B.Point b) := c.factor * c.error (c.obs x)

/-- The unconditioned first moment with its own loss. -/
def Price.bound (c : Price B b) := c.factor * (c.loss * ∫ x, c.error x ∂c.μ)

/-- Estimate the projected row in the conditioned experiment. -/
theorem Price.estimate (c : Price B b) :
    Integrable c.cost (B.product b) ∧ (∀ᵐ x ∂B.product b, 0 ≤ c.cost x) ∧
    (∫ x, c.cost x ∂B.product b) ≤ c.bound := by
  have hi := c.integrable.smul_measure (ENNReal.ofReal_ne_top (r := c.loss))
  have hm := hi.mono_measure c.sample.dominates
  have hp := Measure.ae_smul_measure c.positive (ENNReal.ofReal c.loss)
  refine ⟨(hm.comp_measurable c.measurable).const_mul _, ?_, ?_⟩
  · have h := ae_of_ae_map c.measurable.aemeasurable ((ae_mono c.sample.dominates) hp)
    exact h.mono fun _ hx => mul_nonneg c.scale hx
  · unfold cost bound
    rw [integral_const_mul, ← integral_map c.measurable.aemeasurable hm.aestronglyMeasurable]
    apply mul_le_mul_of_nonneg_left _ c.scale
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal c.nonneg, smul_eq_mul]
      using integral_mono_measure c.sample.dominates hp hi

/-- Cover the arithmetic failures at this cloud index. Template
exceptions are handled separately by `Sampling.Plan.select`. -/
structure Cloud (B : Model) (n j b : ℕ) where
  exceptional : Set (B.Point b)
  measurable : MeasurableSet exceptional
  price : Fin n → Price B b
  cover : ∀ᵐ x ∂B.product b, x ∈ B.bad b j →
    x ∈ exceptional ∨ ∃ a, 1 ≤ (price a).cost x

/-- Lemma 23.2 (`lem:orbit`), §23.8 and (23.1)–(23.3).
Use the marginal of each row separately. Its original probability
law may be a different one from the laws of every other row. Transfer
each integral by domination and regroup the joint experiment only once. -/
theorem moments (c : ∀ b, Cloud B n j b) (r : Fin n → ℝ)
    (he : Tendsto (fun b => (B.product b).real (c b).exceptional) l (𝓝 0))
    (hc : ∀ a, ∀ᶠ b in l, ((c b).price a).bound ≤ r a) :
    ∀ ε > (0 : ℝ), ∀ᶠ b in l, B.experiment.Moments b j r ε := by
  intro ε hε
  filter_upwards [he.eventually_lt_const hε, eventually_all.mpr hc] with b hε' hb
  have hi := fun a => ((c b).price a).estimate
  refine B.moments (c b).exceptional (c b).measurable (fun a => ((c b).price a).cost)
    (fun a => (hi a).1) ?_ hε'.le ?_
  · exact (eventually_all.mpr fun a => (hi a).2.1).and (c b).cover
  · intro a
    exact (integral_prod _ (hi a).1).symm.trans_le ((hi a).2.2.trans (hb a))

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W}

/-- Each list depth has fixed rows. At fixed scale one filter works
for their means, the template events and the deterministic tests. -/
def Arithmetic (P : Plan band x) : Prop :=
  ∀ i m, P.valid i m → ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    (P.T i m).Vanishes l ∧ (∀ a, ∀ᶠ b in l, P.keep i m a b) ∧
    ∀ j, ∃ c : ∀ b, Cloud (P.B i m) (P.count m) j b,
      Tendsto (fun b => ((P.B i m).product b).real (c b).exceptional) l (𝓝 0) ∧
      ∀ a, ∀ᶠ b in l, ((c b).price a).bound ≤ (P.rows m a).bound i

/-- Use the estimates on the original cloud before extracting
the subsequences in the joint construction. -/
theorem Arithmetic.estimates {P : Plan band x} (h : Arithmetic P) : P.Estimates := by
  intro i m hv
  obtain ⟨l, hl, ht, hT, hk, hs⟩ := h i m hv
  refine ⟨l, hl, ht, hT, hk, fun j => ?_⟩
  obtain ⟨c, he, hc⟩ := hs j
  exact moments c _ he hc


end
end SectionConjecture.LogBound.Construction
