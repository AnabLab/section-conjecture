import Mathlib.Topology.Sequences
import SectionConjecture.LogBound.Flags.Windows

/-!
# Uniformity for a growing set of markings

For the passage to (21.1), addendum Lemma 10 and Proposition 16, the
subsequence hypothesis must hold after *every* restriction to increasing
scales (issue #177). Otherwise even a singleton at each scale with
alternating errors 0 and 1 would have a good subsequence.

We state the upper-limit bounds as eventual inequalities for every larger
tolerance. This form works without assuming boundedness across scales.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

namespace Markings

variable {Γ : ℕ → Type*} {e : ∀ k, Γ k → ℝ} {ε : ℝ}

/-- Corrected addendum Lemma 10 for (21.1). A bad subsequence can be
tested directly, even when choices on intervening scales have small errors. -/
theorem uniform_of_subsequence
    (h : ∀ s : ℕ → ℕ, StrictMono s → ∀ g : ∀ i, Γ (s i),
      ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ r > ε, ∀ᶠ i in atTop, e (s (t i)) (g (t i)) ≤ r) :
    ∀ r > ε, ∀ᶠ k in atTop, ∀ g, e k g ≤ r := by
  intro r hr
  by_contra bad
  obtain ⟨s, hs, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  have hx (i : ℕ) : ∃ g, ¬e (s i) g ≤ r := not_forall.mp (hb i)
  choose g hg using hx
  obtain ⟨t, _, ht⟩ := h s hs g
  obtain ⟨i, hi⟩ := (ht r hr).exists
  exact hg (t i) hi

/-- Addendum Proposition 16, the compactness step for (21.1).
The index can combine a centre, a lift and a marking. Only the centres
need a compact space. The preparation data used in `e` are fixed. -/
theorem uniform_of_compact {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) (centre : ∀ k, Γ k → X)
    (hc : ∀ k g, centre k g ∈ K)
    (h : ∀ s : ℕ → ℕ, StrictMono s → ∀ g : ∀ i, Γ (s i),
      ∀ z ∈ K, Tendsto (fun i => centre (s i) (g i)) atTop (𝓝 z) →
        ∀ r > ε, ∀ᶠ i in atTop, e (s i) (g i) ≤ r) :
    ∀ r > ε, ∀ᶠ k in atTop, ∀ g, e k g ≤ r := by
  apply uniform_of_subsequence
  intro s hs g
  obtain ⟨z, hz, t, ht, hlim⟩ := hK.tendsto_subseq (fun i => hc (s i) (g i))
  exact ⟨t, ht, h (s ∘ t) (hs.comp ht) (fun i => g (t i)) z hz hlim⟩

/-- Proposition 16 can also start with estimates on *full* sequences
whose centres converge, provided one can fill skipped scales over each
possible limiting centre. Such a filling does not change the chosen
subsequence, and its centres still converge. -/
theorem uniform_of_full_sequences {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) (centre : ∀ k, Γ k → X)
    (hc : ∀ k g, centre k g ∈ K)
    (fill : ∀ z ∈ K, ∀ k, ∃ g, centre k g = z)
    (h : ∀ g : ∀ k, Γ k, ∀ z ∈ K, Tendsto (fun k => centre k (g k)) atTop (𝓝 z) →
      ∀ r > ε, ∀ᶠ k in atTop, e k (g k) ≤ r) :
    ∀ r > ε, ∀ᶠ k in atTop, ∀ g, e k g ≤ r := by
  apply uniform_of_compact hK centre hc
  intro s hs g z hz hlim r hr
  have ext (k : ℕ) : ∃ y : Γ k, (∀ i (hi : s i = k), (hi ▸ g i : Γ k) = y) ∧
      (k ∉ Set.range s → centre k y = z) := by
    by_cases hk : k ∈ Set.range s
    · obtain ⟨i, rfl⟩ := hk
      refine ⟨g i, ?_, fun h => (h ⟨i, rfl⟩).elim⟩
      intro j hj
      obtain rfl := hs.injective hj
      rfl
    · obtain ⟨y, hy⟩ := fill z hz k
      exact ⟨y, fun i hi => (hk ⟨i, hi⟩).elim, fun _ => hy⟩
  choose f hf houtside using ext
  have hfg (i : ℕ) : f (s i) = g i := (hf (s i) i rfl).symm
  have hlim' : Tendsto (fun k => centre k (f k)) atTop (𝓝 z) := by
    intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hU)
    refine eventually_atTop.mpr ⟨s N, ?_⟩
    intro k hk
    change centre k (f k) ∈ U
    by_cases hks : k ∈ Set.range s
    · obtain ⟨i, rfl⟩ := hks
      rw [hfg]
      exact hN i (hs.le_iff_le.mp hk)
    · rw [houtside k hks]
      exact mem_of_mem_nhds hU
  filter_upwards [hs.tendsto_atTop.eventually (h f z hz hlim' r hr)] with i hi
  simpa only [hfg] using hi

/-- Supremum form of the uniform bound in (21.1), addendum Lemma 10. -/
theorem uniform_sup [∀ k, Nonempty (Γ k)]
    (h : ∀ r > ε, ∀ᶠ k in atTop, ∀ g, e k g ≤ r) :
    ∀ r > ε, ∀ᶠ k in atTop, (⨆ g, e k g) ≤ r :=
  fun r hr => (h r hr).mono fun _ hk => ciSup_le hk

/-- Finite RMS conclusion of addendum Lemma 10 for (21.1). There is no
bound on the size of the list of markings at each scale. -/
theorem uniform_rms {n : ℕ → ℕ} {a : ∀ k, Fin (n k) → ℝ} (hε : 0 ≤ ε)
    (ha : ∀ k i, 0 ≤ a k i) (h : ∀ r > ε, ∀ᶠ k in atTop, ∀ i, a k i ≤ r) :
    ∀ r > ε, ∀ᶠ k in atTop, rms (a k) ≤ r := by
  intro r hr
  filter_upwards [h r hr] with k hk
  apply (Real.sqrt_le_left (hε.trans hr.le)).mpr
  calc
    meanSq (a k) ≤ ∑ _i : Fin (n k), (n k : ℝ)⁻¹ * r ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha k i) (hk i) 2) (by positivity)
    _ ≤ r ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) mul_inv_le_one

end Markings

end SectionConjecture.LogBound.Flags
