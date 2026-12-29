import SectionConjecture.LogBound.SeedEstimates.ImageOpen

/-!
# Use the same localization on the horizontal map and the incoming series

Put the tests in the exact form used by `compact_image`, before choosing
the compact set or any of its evaluations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open scoped PowerSeries

variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ}

theorem image_map (φ : R →+* S) (f : Matrix (Fin n) (Fin m) R)
    (P : Matrix (Fin m) (Fin m) R⟦X⟧) :
    (f.map PowerSeries.C * P).map (PowerSeries.map φ) =
      (f.map φ).map PowerSeries.C * P.map (PowerSeries.map φ) := by
  rw [Matrix.map_mul]
  congr 1
  ext i j
  simp only [Matrix.map_apply, PowerSeries.map_C]

/-- The same horizontal matrix and series over one principal open give
the input to the compact family estimate for both centres. -/
theorem ready_image [IsDomain R] (d : Fin m → ℤ)
    (f : Matrix (Fin n) (Fin m) R) (P : Matrix (Fin m) (Fin m) R⟦X⟧)
    (hf : (f.map (algebraMap R (FractionRing R))).rank = n)
    (hP : (P.map PowerSeries.constantCoeff).det ≠ 0) :
    ∃ (q : GradedChoice m n) (h : R), h ≠ 0 ∧
      let ι := algebraMap R (Localization.Away h)
      q.Tests d ((f.map ι).map PowerSeries.C * P.map (PowerSeries.map ι)) := by
  obtain ⟨q,h,hn,tests⟩ := exists_graded_open d f P hf hP
  rw [image_map] at tests
  exact ⟨q,h,hn,tests⟩

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
