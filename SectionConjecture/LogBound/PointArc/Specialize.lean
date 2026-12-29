import SectionConjecture.LogBound.PointArc.Errors
import SectionConjecture.LogBound.PointArc.Samples
import SectionConjecture.LogBound.PointArc.Tame

/-!
# Matching the ordinary coordinates with the deep tail estimate

Trperiod 981–1009. The errors supplied by the truncation estimate
are used at the very same time value. Only the error slots change.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PointRoots
open scoped Classical

variable {I J L M K : Type} [Field K] [Fintype L] [Fintype M] [Fintype I]
  {N : ℕ} {v : Option Nat.Primes}
  {σ : K →+* completedAt v} {z : L → completedAt v} {e : L → ℕ+} {g : L → ℝ}
  {z' : M → completedAt v} {e' : M → ℕ+} {g' : M → ℝ}
  (ι : I ↪ M) (t : I) (b : J ↪ I) (n : ℕ) (c : J → ℕ → K)
  (P Q : J → K) (hP : ∀ i, P i ≠ 0) (hQ : ∀ i, Q i ≠ 0)
  (hc : ∀ i, c i 0 ≠ 0)
  (hz : ∀ j, ‖z j‖ < rad e g j)
  (hp : ∀ i, Priced (c i) ι t (b i) n v σ N g')

variable {θ : completedAt v} {D : ℝ}
  (ht : z' (ι t) ^ (e' (ι t) : ℕ) = θ) (htb : t ∉ Set.range b)
  (hs : ∀ i, i ∉ Set.range (b.trans ι) → ‖z' i‖ < rad e' g' i)
  (hg : ∀ j, g' (ι (b j)) < D) (hQ₀ : ∀ i, Q i ^ N = c i 0)

include ht htb hs hg hQ₀ in
/-- Complete the receiver at the prescribed error values. The two
roots of a point coordinate need only agree after taking powers. -/
theorem specialize (x : J → K) (hx : ∀ i, P i ^ N = x i)
    (hd : ∀ i, ‖σ (x i) - partialSum (c i) n σ θ‖ ≤ Real.exp (-D)) :
    ∃ (y : M → completedAt v) (ha : ∀ j, ‖y j‖ < rad e' g' j),
      (∀ i, i ∉ Set.range (b.trans ι) → y i = z' i) ∧
      y (ι t) ^ (e' (ι t) : ℕ) = θ ∧
      (∀ i, y (ι (b i)) ^ (e' (ι (b i)) : ℕ) = σ (x i) - partialSum (c i) n σ θ) ∧
      (constant P hP hz N σ).value = (arc ι t b n c Q hQ hc ha hp).value := by
  let err := fun i => σ (x i) - partialSum (c i) n σ θ
  obtain ⟨y, hkeep, hpow, ha⟩ := correct (b.trans ι) z' err hs hd hg
  have ht' : y (ι t) ^ (e' (ι t) : ℕ) = θ := by
    rw [hkeep (ι t) (by
      rintro ⟨j, h⟩
      exact htb ⟨j, ι.injective h⟩), ht]
  exact ⟨y, ha, hkeep, ht', hpow,
    value_match ι t b n c P Q hP hQ hc hz ha hp ht' hpow hQ₀ x hx (fun _ => rfl)⟩

/-- Read the coefficients in the field of the two marked calculations. -/
def coefficients {F : Type} [Field F] (φ : F →+* K) (X : J → PowerSeries F) (i : J) (m : ℕ) :
    K := φ (PowerSeries.coeff m (X i))

omit [Fintype I] [Fintype L] [Fintype M] in
theorem truncation {F : Type} [Field F] (φ : F →+* K) (X : J → PowerSeries F) (i : J) :
    partialSum (coefficients φ X i) n σ θ =
      (PowerSeries.trunc (n + 1) (X i)).eval₂ (σ.comp φ) θ := by
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  rfl

end
end SectionConjecture.LogBound.PointArc
