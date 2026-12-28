import SectionConjecture.LogBound.GeneratingLine.GroundEquation
import SectionConjecture.LogBound.GeneratingLine.TwoAxes

/-! A single horizontal equation for all simultaneous cusp directions. -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes

variable {ι F : Type} [Fintype ι] [Field F] [Algebra F ℂ]
    (z : ι → Bool) (p : MvPolynomial ι F)

/-- Substitute the common vertical factor and require the residual cusp
coordinates to be units. The two extra factors are imposed by `chartOpen`. -/
def test : MvPolynomial (Bool ⊕ ι) F :=
  (∏ i ∈ Finset.univ.filter (fun i => z i = true), MvPolynomial.X (Sum.inr i)) *
    MvPolynomial.aeval (collapse z (MvPolynomial.X (R := F))) p

variable (y : Bool ⊕ ι → ℂ)

theorem test_eval :
    MvPolynomial.aeval y (test z p) =
      (∏ i ∈ Finset.univ.filter (fun i => z i = true), y (.inr i)) *
        MvPolynomial.aeval (collapse z y) p := by
  have eq : (fun i => MvPolynomial.aeval y (collapse z (MvPolynomial.X (R := F)) i)) =
      collapse z y := by
    funext i
    cases h : z i <;> simp [collapse, h]
  rw [test, map_mul, map_prod, MvPolynomial.comp_aeval_apply, eq]
  simp only [MvPolynomial.aeval_X]

theorem test_ne_zero :
    MvPolynomial.aeval y (test z p) ≠ 0 ↔
      (∀ i, z i = true → y (.inr i) ≠ 0) ∧ MvPolynomial.aeval (collapse z y) p ≠ 0 := by
  rw [test_eval, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem test_open :
    chartOpen left right (test z p) y ↔
      y left ≠ 0 ∧ y right ≠ 0 ∧ (∀ i, z i = true → collapse z y i ≠ 0) ∧
        MvPolynomial.aeval (collapse z y) p ≠ 0 := by
  rw [chartOpen, test_ne_zero]
  constructor
  · rintro ⟨hl, hr, hu, hp⟩
    refine ⟨hl, hr, fun i hi => ?_, hp⟩
    simp only [collapse, hi, ↓reduceIte]
    exact mul_ne_zero hl (hu i hi)
  · rintro ⟨hl, hr, hu, hp⟩
    refine ⟨hl, hr, fun i hi => ?_, hp⟩
    have h := hu i hi
    simp only [collapse, hi, ↓reduceIte, mul_ne_zero_iff] at h
    exact h.2

theorem test_up {b : ι → ℂ} (hb : ∀ i, z i = true → b i = 0) :
    MvPolynomial.aeval (up z b) (test z p) ≠ 0 ↔ MvPolynomial.aeval b p ≠ 0 := by
  rw [test_ne_zero, collapse_up z hb]
  exact and_iff_right (fun i hi => by simp [up, hi])

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes
