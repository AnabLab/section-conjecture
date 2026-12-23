import SectionConjecture.PartI.LogTestPlaces

/-!
# The simultaneous logarithm test

For the second test of Criterion 6.1, the common list of coefficients from the
bounded-span test works at all finite places above the testing prime.
-/

open IsDedekindDomain NumberField SAV

namespace SectionConjecture.PartI

open AV

variable {K : Type} [Field K] [NumberField K]

private theorem finite_places_norm_natCast_lt_one (ℓ : ℕ) [Fact ℓ.Prime] :
    {w : HeightOneSpectrum (𝓞 K) | ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1}.Finite := by
  let I : Ideal (𝓞 K) := Ideal.span {(ℓ : 𝓞 K)}
  have hI : I ≠ 0 := by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  refine (Ideal.finite_factors hI).subset fun w hw ↦ ?_
  have hw' : ‖(ℓ : w.adicCompletion K)‖ < 1 := hw
  have hm := (FinitePlace.norm_lt_one_iff_mem K w (ℓ : 𝓞 K)).mp (by
    simpa only [map_natCast] using hw')
  exact (Ideal.dvd_span_singleton.mpr hm)

/-- In the logarithm test of Criterion 6.1 (`crit:sc`, `eq:mv`), one list of
coefficients expresses the logarithms at all the places above the testing prime. -/
def JointLogTest (J : AbVar K)
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion)
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  let W := {w : HeightOneSpectrum (𝓞 K) // ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1}
  ∀ O : OriginChart J,
    ∃ ι : ∀ w : W, ℚ_[ℓ] →+* (SAV.Place.finite w.val).Completion,
      (∀ w, Continuous (ι w)) ∧ ∃ c : J.Point K →₀ ℚ_[ℓ],
        ∀ (w : W) (u : O.Logarithm (SAV.Place.finite w.val).Completion),
          u.log (y w.val) = c.sum fun P a ↦ ι w a • u.log (J.map (Algebra.ofId K _) P)

/-- The bounded span condition in Criterion 6.1 gives the simultaneous logarithm test
at a fixed prime `ℓ`, with one list of coefficients for all places above `ℓ`. -/
theorem jointLogTest_of_boundedSpanTest (J : AbVar K)
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (h : ∀ (d : ℕ)
      (L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+
        (Fin d → ℚ_[ℓ])), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) →
      L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun P : J.Point K =>
        L (fun w => J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P))) :
    JointLogTest J y ℓ := by
  classical
  intro O
  let S := {w : HeightOneSpectrum (𝓞 K) | ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1}
  have hS : S.Finite := finite_places_norm_natCast_lt_one ℓ
  let W := hS.toFinset
  have hW : ∀ w ∈ W, ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1 :=
    fun w hw ↦ hS.mem_toFinset.mp hw
  have hspan : BoundedSpanTest ℓ y (Set.range fun (P : J.Point K)
      (w : HeightOneSpectrum (𝓞 K)) => J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P) :=
    (boundedSpanTest_range_iff _ _).mpr h
  obtain ⟨ι, hι, c, hc⟩ := exists_coefficients_at_places J O ℓ W hW y hspan
  let e (w : S) : W := ⟨w.val, hS.mem_toFinset.mpr w.property⟩
  exact ⟨fun w ↦ ι (e w), fun w ↦ hι (e w), c, fun w u ↦ hc (e w) u⟩

end SectionConjecture.PartI
