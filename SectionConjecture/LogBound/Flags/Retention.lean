import SectionConjecture.LogBound.Flags.Calibration
import SectionConjecture.LogBound.Flags.Uniformity

/-!
# Uniform estimates on a retained subsequence

Erratum A-1, corrected addendum Lemma 10 and Proposition 16
for (21.1). The calibration filter can be finer than `atTop`.
Extract the bad indices inside a growing finite list of preparation
conditions. No sequence is required to converge to that filter.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

noncomputable section

namespace Markings

variable {l : Filter ℕ} {keep : ℕ → ℕ → Prop}

/-- At the nth bad index, retain the first n+1 conditions. They
may include any countable list of events of the original filter. -/
theorem extract_retained (hl : l ≤ atTop)
    (hk : ∀ n, ∀ᶠ i in l, keep n i) {bad : ℕ → Prop} (hb : ∃ᶠ i in l, bad i) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i, bad (s i)) ∧ ∀ i n, n ≤ i → keep n (s i) := by
  have h (n : ℕ) : ∃ i, bad i ∧ n ≤ i ∧ ∀ m : Fin (n+1), keep m i := by
    exact (hb.and_eventually (((eventually_ge_atTop n).filter_mono hl).and
      (eventually_all.mpr fun m : Fin (n+1) => hk m))).exists
  choose f hf hle hkeep using h
  obtain ⟨t,ht,hs⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_atTop_mono hle tendsto_id)
  refine ⟨f ∘ t, hs, fun i => hf _, fun i n hni => ?_⟩
  exact hkeep (t i) ⟨n, Nat.lt_succ_of_le (hni.trans (ht.id_le i))⟩

/-- Use a convergent subsequence of centres inside a retained
bad subsequence. All data defining the error are fixed before
the subsequence is chosen. -/
theorem uniform_retained {Γ : ℕ → Type*} {e : ∀ i, Γ i → ℝ} {ε : ℝ}
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (hl : l ≤ atTop) (hk : ∀ n, ∀ᶠ i in l, keep n i)
    {K : Set X} (hK : IsCompact K) (centre : ∀ i, Γ i → X)
    (hc : ∀ i y, centre i y ∈ K)
    (h : ∀ s : ℕ → ℕ, StrictMono s → (∀ i n, n ≤ i → keep n (s i)) →
      ∀ y : ∀ i, Γ (s i), ∀ z ∈ K, Tendsto (fun i => centre (s i) (y i)) atTop (𝓝 z) →
        ∀ r > ε, ∀ᶠ i in atTop, e (s i) (y i) ≤ r) :
    ∀ r > ε, ∀ᶠ i in l, ∀ y, e i y ≤ r := by
  intro r hr
  by_contra hf
  obtain ⟨s,hs,hbad,hkeep⟩ := extract_retained hl hk (not_eventually.mp hf)
  have he : ∀ r > ε, ∀ᶠ i in atTop, ∀ y, e (s i) y ≤ r := by
    refine uniform_of_compact (Γ := fun i => Γ (s i)) (e := fun i => e (s i))
      hK (fun i => centre (s i)) (fun i => hc _) ?_
    intro t ht
    exact h (s ∘ t) (hs.comp ht) fun i n hni => hkeep _ _ (hni.trans (ht.id_le i))
  obtain ⟨i,hi⟩ := (he r hr).exists
  exact hbad i hi

end Markings
namespace Calibration.Amplitudes

variable {w : Survey} {r : w.Schedule} {g : Calibration r} (a : g.Amplitudes)

/-- A retained scale has one dyadic level valid for all seeds.
The energy threshold and mode index can be sharpened along the
bad subsequence, while keeping the leakage estimate itself. -/
def Ready (n i : ℕ) : Prop :=
  n ≤ a.m i ∧ (∀ y, g.E i y ≤ 1 / (n + 1 : ℝ)) ∧
    ∀ y, g.E i y / Amplitude.dyadic (a.m i) + Amplitude.dyadic (a.m i) ≤
      2 * Amplitude.dyadic (a.m i)

theorem ready (n : ℕ) : ∀ᶠ i in g.l, a.Ready n i :=
  (a.grows.eventually_ge_atTop n).and ((g.small _ (by positivity :
    0 < 1 / (n + 1 : ℝ))).and a.leaks)

/-- The subsequence test for (21.1), with energy and amplitude
data already fixed. `keep` can include further geometric preparation
requirements. The centres range over the actually occurring labels. -/
theorem uniform {Γ : ℕ → Type*} {e : ∀ i, Γ i → ℝ} {ε : ℝ}
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {keep : ℕ → ℕ → Prop} (hk : ∀ n, ∀ᶠ i in g.l, keep n i)
    {K : Set X} (hK : IsCompact K) (centre : ∀ i, Γ i → X)
    (hc : ∀ i y, centre i y ∈ K)
    (h : ∀ s : ℕ → ℕ, StrictMono s → (∀ i, a.Ready i (s i)) →
      (∀ i n, n ≤ i → keep n (s i)) → ∀ y : ∀ i, Γ (s i), ∀ z ∈ K,
      Tendsto (fun i => centre (s i) (y i)) atTop (𝓝 z) →
        ∀ d > ε, ∀ᶠ i in atTop, e (s i) (y i) ≤ d) :
    ∀ d > ε, ∀ᶠ i in g.l, ∀ y, e i y ≤ d := by
  refine Markings.uniform_retained (keep := fun n i => a.Ready n i ∧ keep n i)
    g.large (fun n => (a.ready n).and (hk n)) hK centre hc ?_
  intro s hs hf
  exact h s hs (fun i => (hf i i le_rfl).1) (fun i n hni => (hf i n hni).2)

end Calibration.Amplitudes
namespace Calibration.Amplitudes

variable {w : Survey} {r : w.Schedule} {g : Calibration r} {a : g.Amplitudes}
  {s : ℕ → ℕ}

/-- The single amplitude still vanishes on any retained sequence.
Only the pointwise lower bound on the dyadic level is used. -/
theorem small_on (hs : ∀ i, a.Ready i (s i)) :
    Tendsto (fun i => Amplitude.dyadic (a.m (s i))) atTop (𝓝 0) := by
  have hm : Tendsto (a.m ∘ s) atTop atTop :=
    tendsto_atTop_mono (fun i => (hs i).1) tendsto_id
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    hm).inv_tendsto_atTop

/-- The energy bound survives every choice of labels on the
retained subsequence, with no bound on their number. -/
theorem energy_on (hs : ∀ i, a.Ready i (s i)) (y : ∀ i, g.Γ (s i))
    (hn : ∀ i, 0 ≤ g.E (s i) (y i)) :
    Tendsto (fun i => g.E (s i) (y i)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat hn fun i => (hs i).2.1 _
/-- The transport leakage used in the proof of Proposition 15
tends to zero for every varying family of labels. -/
theorem leakage_on (hs : ∀ i, a.Ready i (s i)) (y : ∀ i, g.Γ (s i))
    (hn : ∀ i, 0 ≤ g.E (s i) (y i)) :
    Tendsto (fun i => g.E (s i) (y i) / Amplitude.dyadic (a.m (s i)) +
      Amplitude.dyadic (a.m (s i))) atTop (𝓝 0) := by
  have hu := (small_on hs).const_mul 2
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => ?_) (fun i => (hs i).2.2 _)
  have hp : 0 < Amplitude.dyadic (a.m (s i)) := by unfold Amplitude.dyadic; positivity
  exact add_nonneg (div_nonneg (hn i) hp.le) hp.le

end Calibration.Amplitudes

end
end SectionConjecture.LogBound.Flags
