import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Keep the original cloud parameter under thinning

Section 23.8 and Lemma 23.2. The ultrafilter follows both
subsequences, leaving the replica and the shift untouched.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter

variable {X : ℕ → Type*} {τ : ℕ → ℕ} {u : Ultrafilter ℕ}

/-- Extend dependent data along a strictly increasing list
without changing the original entries. In particular this
works for thermal prices, whose types depend on the cloud day. -/
theorem extend (hx : ∀ n, Nonempty (X n)) (ht : StrictMono τ)
    (v : ∀ i, X (τ i)) : ∃ w : ∀ n, X n, ∀ i, w (τ i) = v i := by
  have h (n : ℕ) : ∃ x : X n, ∀ i, ∀ e : τ i = n, e ▸ v i = x := by
    by_cases hy : ∃ j, τ j = n
    · obtain ⟨j, rfl⟩ := hy
      refine ⟨v j, fun i e => ?_⟩
      obtain rfl := ht.injective e
      rfl
    · exact ⟨(hx n).some, fun i e => (hy ⟨i, e⟩).elim⟩
  choose w hw using h
  exact ⟨w, fun i => (hw _ i rfl).symm⟩

/-- The price systems use the original, unthinned cloud
number. Transport the fixed cloud ultrafilter to that index. -/
theorem free (hu : u.toFilter ≤ atTop) (ht : StrictMono τ) :
    (u.map τ).toFilter ≤ atTop :=
  ht.tendsto_atTop.mono_left hu

/-- The values on skipped days never enter an asymptotic
test. This holds for any predicate on the original index. -/
theorem days {P : ℕ → Prop} :
    (∀ᶠ b in u.map τ, P b) ↔ ∀ᶠ i in u, P (τ i) :=
  eventually_map

end
end SectionConjecture.LogBound.ThermalSamples
