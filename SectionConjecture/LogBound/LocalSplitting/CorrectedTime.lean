import SectionConjecture.LogBound.LocalSplitting.CorrectedArc
import SectionConjecture.LogBound.SignedSamples.ArcTuple

/-!
# A corrected tuple over a prescribed time marking

Trperiod 982–1013. Choose the time root before comparing the rings,
with the original errors and all the original passive arguments.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith
attribute [local instance] primes_fact

/-- Realize every lower marking of a prescribed time root in the same
corrected tuple. Only the time entry may change. -/
theorem Corrected.marked_time {p : Nat.Primes} {F X A : Type} [Field F]
    {c n : ℕ} {R k ε : ℝ} {φ : F →+* ℂ_[p.val]} {arc : X → PowerSeries F}
    {t : A} {err : X → A} {e : A → ℕ+} {θ : ℂ_[p.val]} {x : X → ℂ_[p.val]}
    {z : A → ℂ_[p.val]} (hz : Corrected p c n R k ε φ arc t err e θ x z)
    (ht : t ∉ Set.range err) {m : ℕ} (hd : m ∣ (e t : ℕ))
    {a : ℂ_[p.val]} (ha : a ^ m = θ) :
    ∃ u : A → ℂ_[p.val], (∀ j, j ≠ t → u j = z j) ∧
      Corrected p c n R k ε φ arc t err e θ x u ∧
      ∀ d : ℕ, d ∣ m → u t ^ ((e t : ℕ) / d) = a ^ (m / d) := by
  classical
  obtain ⟨r, hr, hlow⟩ := SignedSamples.MarkedRows.LeadGates.marked_time (e t).pos hd ha
  have hne (j : X) : err j ≠ t := fun h => ht ⟨j, h⟩
  have hnorm : ‖r‖ ^ (e t : ℕ) = ‖z t‖ ^ (e t : ℕ) := by
    rw [← norm_pow, ← norm_pow, hr, hz.time]
  refine ⟨Function.update z t r, fun j hj => Function.update_of_ne hj _ _,
    ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩, fun d hd' => ?_⟩
  · rw [Function.update_self]
    exact hr
  · rw [Function.update_self, hnorm]
    exact hz.small
  · rw [Function.update_self, hnorm]
    exact hz.scale
  · rw [Function.update_of_ne (hne j)]
    exact hz.error j
  · rw [Function.update_of_ne (hne j)]
    exact hz.bound j
  · rw [Function.update_of_ne (hne j)]
    exact hz.deep j
  · rw [Function.update_self]
    exact hlow d hd'

end SectionConjecture.LogBound.LocalSplitting.Receiver
