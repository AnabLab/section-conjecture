import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# A single translation for the private phases

Lemma 23.2 (`lem:orbit`), first paragraph of the proof. The number
of circles is fixed at a given scale. The translation is chosen
before the cloud, its ultrafilter and the tests to be applied.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- No nonconstant character is fixed by this translation. -/
def Nonresonant {d : ℕ} (v : UnitAddTorus (Fin d)) : Prop :=
  ∀ m : Fin d → ℤ, m ≠ 0 → mFourier m v ≠ 1

/-- Lemma 23.2 (`lem:orbit`), existence of a translation with
rationally independent coordinates together with 1. One approach
is to avoid the countably many proper kernels of characters by
Baire on the connected torus. The case of no circles is allowed. -/
theorem exists_nonresonant (d : ℕ) : ∃ v : UnitAddTorus (Fin d), Nonresonant v := by
  sorry

end

end SectionConjecture.LogBound.Flags.PhaseTests
