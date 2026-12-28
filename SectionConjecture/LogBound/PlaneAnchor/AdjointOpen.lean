import SectionConjecture.LogBound.PlaneAnchor.PlaneRefine
import SectionConjecture.LogBound.PlaneAnchor.InfinityOpen
import SectionConjecture.LogBound.PlaneAnchor.PencilModels
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem

/-!
# The adjoint frame on the same pencil

Refine only in the coefficient chart. The new factor is invertible
on the full time-zero face and the map on the punctured chart
preserves the coefficient map to the universal smooth family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients.LegendreFamily
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {S : AffineChart E} {z : ι → S.A}
    {d : ℕ} {F : MvPolynomial (Option (Terms d)) S.A}

/-- Keep the whole face and the original maps into the universal
smooth family and the Legendre time line. In the new chart the
leading coefficient and the derivative resultant are units. -/
theorem adjoint_open (hz : Charted E z) (P : PlaneChart S z F)
    (hf : IsUnit (aeval (R := S.A) (splice (X (σ := Terms d) (R := S.A)) 0) F))
    (a b : Terms d → S.A) (ha : IsUnit (infinityTest a))
    (A : Plain E (Terms d)) (c : Hom P.star.U.H A.H)
    (g : Pass P.star.U.H (line E).H)
    (hc : ∀ i, c.ψ (A.X i) = P.star.loc.ψ (pencil P a b i))
    (hg : ∀ u, coord (g.lift u) = P.star.U.H.eval u (P.star.loc.ψ (P.p (X none)))) :
    let G := F * infinityFactor a b
    IsUnit (aeval (R := S.A) (splice (X (σ := Terms d) (R := S.A)) 0) G) ∧
      ∃ (Q : PlaneChart S z G) (v : Pass Q.star.U.H P.star.U.H),
        IsUnit (infinityTest (pencil Q a b)) ∧
        (∀ i, (c.comp v.toHom).ψ (A.X i) = Q.star.loc.ψ (pencil Q a b i)) ∧
        ∀ u, coord ((g.comp v).lift u) =
          Q.star.U.H.eval u (Q.star.loc.ψ (Q.p (X none))) := by
  intro G
  have live : IsUnit (aeval (R := S.A) (splice (X (σ := Terms d) (R := S.A)) 0) G) := by
    unfold G
    rw [_root_.map_mul, face_infinityFactor]
    exact hf.mul (ha.map C)
  obtain ⟨Q⟩ := exists_planeChart S z G hz live
  obtain ⟨v, hv⟩ := plane_refine P Q (dvd_mul_right _ _)
  refine ⟨live, Q, v, ?_, ?_, ?_⟩
  · have h : IsUnit (Q.p G) := by
      let := Q.p.toRingHom.toAlgebra
      have := Q.away
      exact IsLocalization.Away.algebraMap_isUnit (S := Q.Y.A) G
    have h' := isUnit_of_dvd_unit (map_dvd Q.p.toRingHom
      (dvd_mul_left (infinityFactor a b) F)) h
    unfold infinityFactor at h'
    rw [map_infinityTest] at h'
    exact h'
  · intro i
    change v.ψ (c.ψ (A.X i)) = _
    rw [hc]
    exact hv _
  · intro u
    change coord (g.lift (v.lift u)) = _
    rw [hg]
    change P.star.U.H.loc (v.lift u) _ = _
    rw [v.loc_lift, Hom.pt_apply, hv]
    rfl

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
