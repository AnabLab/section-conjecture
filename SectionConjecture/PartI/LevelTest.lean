import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Transport of the logarithm test at one level

The second test of Criterion 6.1 (`crit:sc`, `eq:mv`) asks that a tuple of local points
lie, after every bounded additive map to a finite-dimensional `ℚ_ℓ`-space, in the span of
the images of the global points. The draft uses three properties of this condition.

* "The logarithmic test is rational and hence passes down" (§6, `sec:solv`): it survives
  additive maps compatible with localization, such as norms to a lower level and factor
  projections (Theorem 7.5, `thm:cutoff`).
* "Dividing by this integer proves the second test over F" (Lemma 8.2, `lem:graph`): it can
  be divided by a positive integer.
* It is stable under sums, so the test for a finite family of tuples gives it for their sum,
  as for the trace in Lemma 8.2.

We prove these for an arbitrary abelian group `G` of local tuples and a set `S ⊆ G` of
diagonal images.
-/

namespace SectionConjecture.PartI

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The logarithm test of draft Criterion 6.1 (`crit:sc`, `eq:mv`) at the prime `ℓ`, for a
tuple `y` of local points and the set `S` of diagonal images of global points: every bounded
additive map to a finite-dimensional `ℚ_ℓ`-space takes `y` into the span of the image of `S`. -/
def BoundedSpanTest (y : G) (S : Set G) : Prop :=
  ∀ (d : ℕ) (L : G →+ (Fin d → ℚ_[ℓ])), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) →
    L y ∈ Submodule.span ℚ_[ℓ] (L '' S)

variable {ℓ}

/-- The test for an indexed family of diagonal images, as stated in
`exists_level_diagonal_of_logTests` (Criterion 6.1, `crit:sc`, `eq:mv`). -/
theorem boundedSpanTest_range_iff {ι : Type*} (y : G) (δ : ι → G) :
    BoundedSpanTest ℓ y (Set.range δ) ↔
      ∀ (d : ℕ) (L : G →+ (Fin d → ℚ_[ℓ])), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) →
        L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun i => L (δ i)) := by
  refine forall_congr' fun d => forall_congr' fun L => ?_
  rw [← Set.range_comp]
  rfl

/-- Enlarging the set of diagonal images preserves the test (Criterion 6.1, `eq:mv`). -/
theorem BoundedSpanTest.mono {y : G} {S T : Set G} (h : BoundedSpanTest ℓ y S) (hST : S ⊆ T) :
    BoundedSpanTest ℓ y T := fun d L hL =>
  Submodule.span_mono (Set.image_mono hST) (h d L hL)

/-- **The test passes down** along additive maps (draft §6, `sec:solv`: "the logarithmic test
is rational and hence passes down"; Theorem 7.5, `thm:cutoff`: the norm to a lower level and
the factor projection). Composition with a bounded map is bounded. -/
theorem BoundedSpanTest.map {y : G} {S : Set G} (h : BoundedSpanTest ℓ y S) (φ : G →+ G') :
    BoundedSpanTest ℓ (φ y) (φ '' S) := by
  intro d L hL
  obtain ⟨B, hB⟩ := hL
  have h' := h d (L.comp φ) ⟨B, fun x => hB (φ x)⟩
  rwa [AddMonoidHom.coe_comp, Set.image_comp] at h'

/-- Transport along an additive map that carries the diagonal images into the diagonal
images of the target (draft §6 and Theorem 7.5, `thm:cutoff`). -/
theorem BoundedSpanTest.map_of_mapsTo {y : G} {S : Set G} {S' : Set G'}
    (h : BoundedSpanTest ℓ y S) (φ : G →+ G') (hφ : Set.MapsTo φ S S') :
    BoundedSpanTest ℓ (φ y) S' :=
  (h.map φ).mono (Set.mapsTo_iff_image_subset.mp hφ)

/-- The test holds at diagonal points (necessity in Criterion 6.1, `crit:sc`). -/
theorem boundedSpanTest_of_mem {y : G} {S : Set G} (hy : y ∈ S) : BoundedSpanTest ℓ y S :=
  fun _ _ _ => Submodule.subset_span ⟨y, hy, rfl⟩

/-- The test is additive in the tuple (the trace in Lemma 8.2, `lem:graph`). -/
theorem BoundedSpanTest.add {y z : G} {S : Set G} (hy : BoundedSpanTest ℓ y S)
    (hz : BoundedSpanTest ℓ z S) : BoundedSpanTest ℓ (y + z) S := fun d L hL => by
  rw [map_add]
  exact add_mem (hy d L hL) (hz d L hL)

/-- The test for a finite sum of tuples (the trace in Lemma 8.2, `lem:graph`). -/
theorem BoundedSpanTest.sum {ι : Type*} (s : Finset ι) {y : ι → G} {S : Set G}
    (hy : ∀ i ∈ s, BoundedSpanTest ℓ (y i) S) : BoundedSpanTest ℓ (∑ i ∈ s, y i) S :=
  fun d L hL => by
  rw [map_sum]
  exact Submodule.sum_mem _ fun i hi => hy i hi d L hL

/-- The test is invariant under multiplication by a positive integer (Lemma 8.2,
`lem:graph`: "Dividing by this integer proves the second test over F"; §6: norm to a
lower level gives `[p^{2g(n−b)}]`). The span is a `ℚ_ℓ`-subspace, where `m` is invertible. -/
theorem boundedSpanTest_nsmul_iff {y : G} {S : Set G} {m : ℕ} (hm : m ≠ 0) :
    BoundedSpanTest ℓ (m • y) S ↔ BoundedSpanTest ℓ y S := by
  refine forall_congr' fun d => forall_congr' fun L => forall_congr' fun _ => ?_
  have hm' : (m : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]
  exact Submodule.smul_mem_iff _ hm'

/-- Division by an integer in Lemma 8.2 (`lem:graph`), in the form used there. -/
theorem BoundedSpanTest.of_nsmul {y : G} {S : Set G} {m : ℕ} (hm : m ≠ 0)
    (h : BoundedSpanTest ℓ (m • y) S) : BoundedSpanTest ℓ y S :=
  (boundedSpanTest_nsmul_iff hm).mp h

end SectionConjecture.PartI
