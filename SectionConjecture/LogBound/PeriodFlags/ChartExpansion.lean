import SectionConjecture.LogBound.TorusCharts.FormalLifts

/-!
# Formal expansion through a prescribed mark

Translate the polynomial variables by the values at the mark and lift
the translated map through the étale algebra. The mark and these
coordinate identities together specify the whole expansion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open MvPowerSeries

variable {h : ℕ} {A : Type} [CommRing A]
  [Algebra (MvPolynomial (Fin h) ℚ) A] [Algebra.Etale (MvPolynomial (Fin h) ℚ) A]

set_option maxHeartbeats 400000 in
/-- An étale chart has a unique expansion over a given complex mark. -/
theorem exists_chart_expansion (φ : A →+* ℂ) :
    ∃! ρ : A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp ρ = φ ∧
      ∀ j, ρ (algebraMap (MvPolynomial (Fin h) ℚ) A (MvPolynomial.X j)) =
        C (φ (algebraMap (MvPolynomial (Fin h) ℚ) A (MvPolynomial.X j))) + X j := by
  let β := φ.comp (algebraMap (MvPolynomial (Fin h) ℚ) A)
  let u : MvPolynomial (Fin h) ℚ →+* MvPowerSeries (Fin h) ℂ :=
    MvPolynomial.eval₂Hom (C.comp (β.comp MvPolynomial.C))
      (fun j => C (β (MvPolynomial.X j)) + X j)
  have hu (j : Fin h) : u (MvPolynomial.X j) = C (β (MvPolynomial.X j)) + X j :=
    MvPolynomial.eval₂Hom_X' (C.comp (β.comp MvPolynomial.C))
      (fun i => C (β (MvPolynomial.X i)) + X i) j
  have residue : β = constantCoeff.comp u := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    change β (MvPolynomial.X j) = constantCoeff (u (MvPolynomial.X j))
    rw [hu, map_add, constantCoeff_C, constantCoeff_X, add_zero]
  obtain ⟨ρ, ⟨coord, atZero⟩, unique⟩ := TorusCharts.Expansion.existsUnique u φ residue
  refine ⟨ρ, ⟨atZero, fun j => (RingHom.congr_fun coord (MvPolynomial.X j)).trans (hu j)⟩, ?_⟩
  rintro g ⟨hg, hx⟩
  refine unique g ⟨?_, hg⟩
  apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
  exact fun j => (hx j).trans (hu j).symm

end SectionConjecture.LogBound.PeriodFlags
