import SectionConjecture.LogBound.PeriodFlags.ChartEtale
import SectionConjecture.LogBound.PeriodFlags.ChartExpansion
import SectionConjecture.LogBound.PeriodFlags.IndependentShift

/-!
# One regular open for all injective expansions

Choose the denominator using the generic point only. Every complex
mark in that open has a formal expansion with prescribed translated
coordinates. Injectivity holds even at nongeneric marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags.ChartField

open MvPowerSeries

variable {h : ℕ} {A K : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [Field K] [Algebra ℚ K]

theorem expansions_on_open (f : A →+* K) (hf : Function.Injective f)
    (x : Fin h → A) (basis : IsTranscendenceBasis ℚ (fun j => f (x j))) :
    ∃ s : A, s ≠ 0 ∧ ∀ φ : A →+* ℂ, φ s ≠ 0 →
      ∃ ρ : A →+* MvPowerSeries (Fin h) ℂ, Function.Injective ρ ∧ constantCoeff.comp ρ = φ ∧
        ∀ j, ρ (x j) = C (φ (x j)) + X j := by
  let P := MvPolynomial (Fin h) ℚ
  let m : P →ₐ[ℚ] A := MvPolynomial.aeval x
  let := m.toRingHom.toAlgebra
  obtain ⟨s, hs, et⟩ := exists_etale_away f hf x basis
  refine ⟨s, hs, fun φ hφ => ?_⟩
  let V := Localization.Away s
  let g : A →+* V := algebraMap A V
  let ψ : V →+* ℂ := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hφ)
  have comm (a : A) : ψ (g a) = φ a := IsLocalization.Away.lift_eq s _ a
  obtain ⟨ρ, hρ, coord⟩ := exists_chart_expansion (h := h) ψ |>.exists
  have hx (j : Fin h) : algebraMap P V (MvPolynomial.X j) = g (x j) := by
    rw [IsScalarTower.algebraMap_apply P A V]
    exact congrArg g (MvPolynomial.aeval_X x j)
  have hy (j : Fin h) : (ρ.comp g) (x j) = C (φ (x j)) + X j := by
    have eq := coord j
    rw [hx, comm] at eq
    exact eq
  refine ⟨ρ.comp g, expansion_injective f hf x basis _ ?_, ?_, hy⟩
  · simp only [hy]
    exact algebraicIndependent_shifted_coordinates (fun j => φ (x j))
  · rw [← RingHom.comp_assoc, hρ]
    exact RingHom.ext comm

end SectionConjecture.LogBound.PeriodFlags.ChartField
