import SectionConjecture.LogBound.PointArc.Specialize

/-!
# The remaining point comparison after correcting the truncation errors

Trperiod 981–1009. Only the ordinary coordinates receive the
truncated arc with its additive errors. The final coordinates use
the actual moving endpoint in both lists.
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
  {F T : Type} [Field F] (φ : F →+* K) (X : J ⊕ T → PowerSeries F)
  (ι : I ↪ M) (t : I) (b : J ↪ I) (n : ℕ)
  (P Q : J → K) (hP : ∀ i, P i ≠ 0) (hQ : ∀ i, Q i ≠ 0)
  (hz : ∀ j, ‖z j‖ < rad e g j) {θ : completedAt v} {D : ℝ}
  (ht : z' (ι t) ^ (e' (ι t) : ℕ) = θ) (htb : t ∉ Set.range b)
  (hs : ∀ i, i ∉ Set.range (b.trans ι) → ‖z' i‖ < rad e' g' i)
  (hg : ∀ j, g' (ι (b j)) < D)

def ordinary : J → ℕ → K := coefficients φ (fun i : J => X (.inl i))

variable (hc : ∀ i, ordinary φ X i 0 ≠ 0)
  (hp : ∀ i, Priced (ordinary φ X i) ι t (b i) n v σ N g')
  (hQ₀ : ∀ i, Q i ^ N = ordinary φ X i 0)

include ht htb hs hg hQ₀ in
/-- Use the tail estimate in the form supplied by
`TorusExpansion.Interpolation.table`. The error powers, including
those of the designated group coordinates, are available before the
endpoint samples are produced. -/
theorem match_iff_endpoint (x : J → K) (hx : ∀ i, P i ^ N = x i)
    (hd : ∀ i, ‖σ (x i) - (PowerSeries.trunc (n + 1) (X (.inl i))).eval₂
      (σ.comp φ) θ‖ ≤ Real.exp (-D)) :
    ∃ (y : M → completedAt v) (ha : ∀ j, ‖y j‖ < rad e' g' j),
      (∀ i, i ∉ Set.range (b.trans ι) → y i = z' i) ∧
      y (ι t) ^ (e' (ι t) : ℕ) = θ ∧
      (∀ i, y (ι (b i)) ^ (e' (ι (b i)) : ℕ) =
        σ (x i) - (PowerSeries.trunc (n + 1) (X (.inl i))).eval₂ (σ.comp φ) θ) ∧
      ∀ (R : Sample T N σ z e g) (S : Sample T N σ y e' g'),
        (join (constant P hP hz N σ) R).value =
          (join (arc ι t b n (ordinary φ X) Q hQ hc ha hp) S).value ↔ R.value = S.value := by
  have htr (i : J) : partialSum (ordinary φ X i) n σ θ =
      (PowerSeries.trunc (n + 1) (X (.inl i))).eval₂ (σ.comp φ) θ :=
    truncation (σ := σ) (θ := θ) n φ (fun j : J => X (.inl j)) i
  obtain ⟨y, ha, hy, hθ, he, h⟩ :=
    specialize ι t b n (ordinary φ X) P Q hP hQ hc hz hp ht htb hs hg hQ₀ x hx
      (fun i => by rw [htr]; exact hd i)
  refine ⟨y, ha, hy, hθ, fun i => by rw [he, htr], ?_⟩
  intro R S
  refine ⟨fun hh => ?_, join_match h⟩
  rw [join_values, join_values] at hh
  exact funext fun i => congrFun hh (.inr i)

end
end SectionConjecture.LogBound.PointArc
