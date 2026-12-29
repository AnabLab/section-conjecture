import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import SectionConjecture.LogBound.TorusCharts.CentredSpread
import SectionConjecture.LogBound.TorusCharts.FormalLifts

/-!
# One formal lift for the scalar ring and the desk

An actual return on the étale marking cover fixes the branch of the
expansion. Restrict the single lift to both rings. Equalities are tested
in the generic field of the spread, before specializing to this branch.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts

open SAV AV Vertical MvPowerSeries

variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R]
    [Algebra E A] [Algebra.Etale E A] {k : Type} [Field k] {h : ℕ}

/-- Expand both rings through a prescribed lift of the scalar point. -/
theorem spread_expansions [Algebra k E] (z : Fin h → E)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (ι : R →+* A) (q : A →+* ℂ) :
    let χ := q.comp (algebraMap E A)
    ∃ (ρ : E →+* MvPowerSeries (Fin h) ℂ) (η : R →+* MvPowerSeries (Fin h) ℂ),
      constantCoeff.comp ρ = χ ∧ constantCoeff.comp η = q.comp ι ∧
      (∀ a, ρ (algebraMap k E a) = C (χ (algebraMap k E a))) ∧
      (∀ i, ρ (z i) = C (χ (z i)) + X i) ∧
      ∀ x y, algebraMap E A x = ι y → ρ x = η y := by
  intro χ
  let L := MvPolynomial (Fin h) k
  let α := MvPolynomial.eval₂Hom (algebraMap k E) z
  let := α.toAlgebra
  have : Algebra.Etale L E := RingHom.etale_algebraMap.mp het
  let u := MvPolynomial.eval₂Hom (C.comp (χ.comp (algebraMap k E)))
    (fun i => C (χ (z i)) + X i)
  have hχ : χ.comp (algebraMap L E) = constantCoeff.comp u := by
    change χ.comp α = _
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext fun a => by simp [α, u]
    · intro i
      simp [α, u]
  obtain ⟨ρ, hρ, _⟩ := Expansion.existsUnique u χ hχ
  have hα : ρ.comp α = u := hρ.1
  obtain ⟨g, hg, _⟩ := Expansion.existsUnique ρ q hρ.2.symm
  refine ⟨ρ, g.comp ι, hρ.2, ?_, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hg.2]
  · intro a
    simpa [α, u] using RingHom.congr_fun hα (MvPolynomial.C a)
  · intro i
    simpa [α, u] using RingHom.congr_fun hα (MvPolynomial.X i)
  · intro x y e
    rw [← hg.1, RingHom.comp_apply, e] <;> rfl

namespace ScalarOpen

variable {G : AbVar k} {n : ℕ} {W : Vertical.Universal G n}
    (U : ScalarOpen W.family) {F : Type} [Field F] [Algebra (MvPolynomial (Fin n) U.C.R) F]
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) F))

theorem toField_injective_of_injective : Function.Injective (U.toField hh hinj) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers U.h)]
  intro a b
  constructor
  · exact congrArg _
  · rw [U.toField_algebraMap, U.toField_algebraMap]
    exact fun e => congrArg _ (hinj e)

end ScalarOpen

namespace Centre

variable {G : AbVar k} {n N : ℕ} {W : Vertical.Universal G n}
    {U : ScalarOpen W.family} {K L Ω F : Type} [Field K] [Field L] [Field Ω] [Field F]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    [Algebra (MvPolynomial (Fin n) U.C.R) F] (B : Centre U N K L)

/-- This is the generic assertion from `DeskList.on_spread` transported
to the principal scalar open. The embedding of the marking field may
be the inclusion of an intermediate field. -/
theorem generic_overlap (hh : (U.restrict B.M.b).h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) F))
    (j : L →+* Ω) (σ : F →+* Ω)
    (base : ∀ a : (MvPolynomial (Fin n) U.C.R), j (algebraMap K L (algebraMap (MvPolynomial (Fin n) U.C.R) K a)) = σ (algebraMap (MvPolynomial (Fin n) U.C.R) F a))
    (d : R →+* F) (ι : R →+* B.ring)
    (desk : ∀ y, j (B.M.e (ι y)) = σ (d y)) :
    letI : Algebra (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) F :=
      inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) F)
    ∀ x y, (U.restrict B.M.b).toField hh hinj x = d y →
      algebraMap (Localization.Away B.chart.h) B.ring x = ι y := by
  letI : Algebra (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) F :=
    inferInstanceAs (Algebra (MvPolynomial (Fin n) U.C.R) F)
  let f := (U.restrict B.M.b).toField hh hinj
  have fbase (a : MvPolynomial (Fin n) U.C.R) :
      f (algebraMap (MvPolynomial (Fin n) U.C.R) (Localization.Away (U.h * B.M.b)) a) =
        algebraMap (MvPolynomial (Fin n) U.C.R) F a :=
    (U.restrict B.M.b).toField_algebraMap hh hinj a
  have eq : (j.comp B.M.e).comp (algebraMap (Localization.Away B.chart.h) B.ring) = σ.comp f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers B.chart.h)
    apply RingHom.ext
    intro a
    exact (congrArg j (B.M.base a)).trans ((base a).trans (congrArg σ (fbase a).symm))
  intro x y h
  apply B.M.injective
  apply j.injective
  exact (RingHom.congr_fun eq x).trans ((congrArg σ h).trans (desk y).symm)

end Centre
end SectionConjecture.LogBound.TorusCharts
