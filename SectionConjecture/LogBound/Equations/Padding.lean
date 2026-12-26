import SectionConjecture.LogBound.Equations.Ambient

/-!
# Reserving the equation columns before the free coordinates

Lemma 12.2 and Proof-Bands §4. Include all potential generator slots
and fill unused ones by zero. After adjoining every monomial multiple,
this adds zero columns at every ordinary and complex Taylor centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Equations.Jet

noncomputable section

open MvPolynomial Function

variable {k K σ τ υ : Type} [Field k] [Field K] (ι : τ ↪ υ)
  (g : τ → MvPolynomial σ k)

/-- Keep the polynomial at its original index. Unused slots vanish. -/
def pad : υ → MvPolynomial σ k := Function.extend ι g 0

@[simp] theorem pad_at (i : τ) : pad ι g (ι i) = g i :=
  ι.injective.extend_apply g 0 i

theorem pad_zero {j : υ} (h : j ∉ Set.range ι) : pad ι g j = 0 :=
  Function.extend_apply' (f := ι) g (0 : υ → MvPolynomial σ k) j h

theorem pad_vanish {c : σ → k} (h : ∀ i, aeval c (g i) = 0) (j : υ) :
    aeval c (pad ι g j) = 0 := by
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hj
    rw [pad_at, h]
  rw [pad_zero _ _ hj, map_zero]

/-- The same reservation before and after changing the ground field. -/
theorem map_pad (φ : k →+* K) :
    MvPolynomial.map φ ∘ pad ι g = pad ι (MvPolynomial.map φ ∘ g) := by
  ext1 j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hj
    simp
  rw [Function.comp_apply, pad_zero _ _ hj, pad_zero _ _ hj, map_zero]

variable (σ) (R : ℕ)

/-- The original list of multiples embeds without changing the monomial. -/
def includeRows : Labels σ τ R ↪ Labels σ υ R :=
  (Embedding.refl _).prodMap ι

variable {σ R}

@[simp] theorem equations_pad (j : Labels σ τ R) :
    equations R (pad ι g) (includeRows σ ι R j) = equations R g j := by
  change monomial j.1.val 1 * pad ι g (ι j.2) = _
  rw [pad_at]; rfl

theorem equations_pad_zero {j : Labels σ υ R} (h : j ∉ Set.range (includeRows σ ι R)) :
    equations R (pad ι g) j = 0 := by
  have hj : j.2 ∉ Set.range ι := by
    rintro ⟨i, hi⟩
    exact h ⟨(j.1, i), Prod.ext rfl hi⟩
  rw [equations, pad_zero _ _ hj, mul_zero]

/-- Invariance of the span for any zero-preserving evaluation. This also
covers adding a fixed arc multiplier and taking a linear quotient. -/
theorem span_pad (R : ℕ) {M : Type*} [AddCommGroup M] [Module k M]
    (f : MvPolynomial σ k → M) (hf : f 0 = 0) :
    Submodule.span k (Set.range (f ∘ equations R (pad ι g))) =
      Submodule.span k (Set.range (f ∘ equations R g)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range (includeRows σ ι R)
    · obtain ⟨i, rfl⟩ := hj
      exact Submodule.subset_span ⟨i, by simp⟩
    rw [Function.comp_apply, equations_pad_zero _ _ hj, hf]
    exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨includeRows σ ι R j, by simp⟩

/-- In particular, padding preserves every complex jet space of
equations, through the same embedding as the centre. -/
theorem complex_span_pad (d R : ℕ) (φ : k →+* ℂ) (c : σ → ℂ) :
    Ambient.span d R c (MvPolynomial.map φ ∘ pad ι g) =
      Ambient.span d R c (MvPolynomial.map φ ∘ g) := by
  rw [map_pad]
  exact span_pad ι _ R _ (map_zero (Ambient.taylor d c))

end
end SectionConjecture.LogBound.Equations.Jet
