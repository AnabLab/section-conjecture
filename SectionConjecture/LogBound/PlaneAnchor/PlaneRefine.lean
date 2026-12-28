import SectionConjecture.LogBound.PlaneAnchor.PlaneMap

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial

/-- A stricter principal open in the same coefficient space induces
a pass on the punctured charts that fixes the polynomial coordinates. -/
theorem plane_refine {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {F G : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F) (Q : PlaneChart S z G)
    (h : F ∣ G) :
    ∃ v : Pass Q.star.U.H P.star.U.H,
      ∀ f, v.ψ (P.star.loc.ψ (P.p f)) = Q.star.loc.ψ (Q.p f) := by
  have hG : IsUnit (Q.p G) := by
    let := Q.p.toRingHom.toAlgebra
    have := Q.away
    exact IsLocalization.Away.algebraMap_isUnit (S := Q.Y.A) G
  let q : MvPolynomial (Option τ) S.A →+* Q.Y.A := Q.p.toRingHom
  have hu : IsUnit (q F) := isUnit_of_dvd_unit (map_dvd Q.p h) hG
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let g : P.Y.A →+* Q.Y.A := IsLocalization.Away.lift F hu
  have hg (p) : g (P.p p) = Q.p p := IsLocalization.Away.lift_eq F hu p
  let m : Hom Q.Y.H P.Y.H := ⟨g, le_rfl, fun r => by
    change g (algebraMap E P.Y.A r) = algebraMap E Q.Y.A r
    rw [← P.p.commutes, ← Q.p.commutes, hg]⟩
  obtain ⟨k, hk⟩ := P.star.factor (m.comp Q.star.loc) (by
    change IsUnit (Q.star.loc.ψ (g (P.p (X none))))
    rw [hg]
    exact Q.star.inlet.unit)
  obtain ⟨v, rfl⟩ := k.exists_pass
  exact ⟨v, fun f => (RingHom.congr_fun (congrArg Hom.ψ hk) (P.p f)).trans
    (congrArg Q.star.loc.ψ (hg f))⟩

end SectionConjecture.LogBound.PlaneAnchor
