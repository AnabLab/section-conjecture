import SectionConjecture.LogBound.RowLaws.Mixture
import SectionConjecture.LogBound.JointPlan.Budget

/-!
# Row entries priced before the joint conditioning

Section 23.8 and Lemma 22.4. Use one and the same function on
the original alternatives for both the initial estimates and
the rates at every later tolerance.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open OAI.NumberTheory.Transcendence.VolumeComparison
open MeasureTheory Sampling JointPlan
attribute [local instance] Model.space Model.aux Model.prob Model.markov
  JointPlan.Source.finite JointPlan.Source.inhabited
  Observation.space

variable {B : Model} {b h : ℕ} {w : JointPlan.Source B b h}
  (c : Channel w) {f : c.observe.X → ℝ} {a : ℝ}

/-- A finite preliminary bound for each alternative gives the
actual entry, including at the finitely many initial indices.
It need not be the bound used for the rate. -/
def entry (ha : 0 ≤ a)
    (hf : ∀ i, ∃ r, Fund (c.observe.source i) f r) : Entry w := by
  have h := fund (I := w.I) (fun i => (hf i).choose_spec)
  exact ⟨c, f, h.integrable, h.clean, a, ha⟩

variable {band : Scales.Band} {k u C : ℝ} (ha : 0 ≤ a)
  (hf : ∀ i, ∃ r, Fund (c.observe.source i) f r)

/-- The charged quantity is the exact projected sample value. -/
theorem entry_cost (z : B.Point b) :
    (entry c ha hf).cost z = a * f (c.observe.see z) := rfl

/-- A bound on the average over alternatives is sufficient.
This is useful for the signed contribution of Lemma 22.4. -/
theorem rate (x : RowCost.Input band k u) {q : w.I → ℝ}
    (hs : ∀ i, Fund (c.observe.source i) f (q i))
    (hr : RowTests.Estimate x C c.L (a * mean q)) :
    (entry c ha hf).Rate band k u C :=
  ⟨x, mean q, fund hs, hr⟩

/-- A separate common upper bound suffices for the ordinary
terms. There is no charge for the cardinality of the list. -/
theorem uniform (x : RowCost.Input band k u) {r : ℝ}
    (hs : ∀ i, Fund (c.observe.source i) f r)
    (hr : RowTests.Estimate x C c.L (a * r)) :
    (entry c ha hf).Rate band k u C := by
  have he : mean (fun _ : w.I => r) = r := by
    rw [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  refine rate c ha hf x (q := fun _ => r) hs ?_
  rw [he]
  exact hr

end
end SectionConjecture.LogBound.RowLaws
