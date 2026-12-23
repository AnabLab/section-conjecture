import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The continuous tests in the orbit argument

Lemma 23.2 (`lem:orbit`). Uniform approximation on the torus suffices
even though the geometric tests depend on the cloud limit. Use the
product of normalized Haar measures throughout.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- Normalized product measure on the private torus. -/
abbrev law (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

variable {d : ℕ}

/-- The convergence needed by `Flags.Errors`, from every starting point. -/
def Averages (v : UnitAddTorus (Fin d)) : Prop :=
  ∀ (w : UnitAddTorus (Fin d)) (f : UnitAddTorus (Fin d) → ℝ), Continuous f →
    Tendsto (fun N : ℕ => (∑ i : Fin N, f (w + i.val • v)) / N)
      atTop (𝓝 (∫ z, f z ∂law d))

/-- Lemma 23.2 (`lem:orbit`), passage from the test on characters
to arbitrary continuous costs. Use Mathlib's
`UnitAddTorus.span_mFourier_closure_eq_top` and translation invariance
of the integral. The character condition is on the increment orbit. -/
theorem of_characters {v : UnitAddTorus (Fin d)}
    (h : ∀ m : Fin d → ℤ, m ≠ 0 →
      Tendsto (fun N : ℕ => (∑ i : Fin N, mFourier m (i.val • v)) / (N : ℂ))
        atTop (𝓝 0)) : Averages v := by
  sorry

end

end SectionConjecture.LogBound.Flags.PhaseTests
