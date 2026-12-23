import SectionConjecture.LogBound.Flags.Amplitude
import SectionConjecture.LogBound.Flags.Passage

/-!
# One sequence from fixed-accuracy comparisons

The last selection in §23. The ordinary geometric targets may
vary with accuracy. Each admissible target must still carry one
common choice working for the whole finite list of readings.
-/

open Filter Topology
open scoped Classical

namespace SectionConjecture.LogBound.MeasuredFlags

open Flags

noncomputable section

variable {h d : ℕ} {l : Filter ℕ}

/-- Both components are tested at every request and reference. -/
def Near (a : Targets h d) (g : Request h d → Test → Reading) (ε : ℝ) : Prop :=
  ∀ ν j, |a.anchor ν j - (g ν j).anchorSq| ≤ ε ∧
    |a.geometric ν j - (g ν j).rms| ≤ ε

private theorem close {a e : ℕ → ℝ} {z : ℝ}
    (he : Tendsto e l (𝓝 0)) (ha : ∀ᶠ i in l, |a i - z| ≤ e i) :
    Tendsto a l (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (by simpa only [Real.dist_eq] using ha) he

/-- Choose the targets and a vanishing allowance simultaneously.
The cap for the diagonal can also include any retained list limits. -/
theorem choose_targets {bound : ℕ → ℕ} (hb : Tendsto bound l atTop)
    {g : Request h d → Test → Reading} {ok : ℕ → Targets h d → ℝ → Prop}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ a, Near a g ε ∧ ok i a ε) :
    ∃ (f : ℕ → Targets h d) (e : ℕ → ℝ), Limits l f g ∧
      Tendsto e l (𝓝 0) ∧ ∀ᶠ i in l, ok i (f i) (e i) := by
  have h' (n : ℕ) := ha (Amplitude.dyadic n) (by unfold Amplitude.dyadic; positivity)
  obtain ⟨m, _, hm, ho⟩ := Amplitude.diagonal hb h'
  let e (i : ℕ) := Amplitude.dyadic (m i)
  have he : Tendsto e l (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hm).inv_tendsto_atTop
  have hn : ∀ᶠ i in l, ∃ a, Near a g (e i) ∧ ok i a (e i) := ho
  have : Nonempty (Targets h d) := ⟨⟨fun _ _ => 0, fun _ _ => 0⟩⟩
  choose! f hf using fun i (a : ∃ a, Near a g (e i) ∧ ok i a (e i)) => a
  have ht : ∀ᶠ i in l, Near (f i) g (e i) ∧ ok i (f i) (e i) :=
    hn.mono fun i hi => hf i hi
  refine ⟨f, e, ?_, he, ht.mono fun _ h => h.2⟩
  exact ⟨fun ν j => close he (ht.mono fun _ h => (h.1 ν j).1),
    fun ν j => close he (ht.mono fun _ h => (h.1 ν j).2)⟩

end
end SectionConjecture.LogBound.MeasuredFlags
