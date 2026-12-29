import SectionConjecture.LogBound.PlaneAnchor.ChartLeading
import SectionConjecture.LogBound.PlaneAnchor.ChartMonic

/-! # Change of field for the two chart equations

The chart coefficient identities, bivariate equation and fibre at infinity
in C2.1–2 of the plane construction on issue #2721 commute with field extension.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

variable {K L : Type} [Field K] [Field L]

/-- Extending coefficients preserves monicity, degrees and the identities
between leading coefficients on the two charts. -/
theorem ChartDegrees.specialize {m : ℕ} {H G : K[X][X]} (h : ChartDegrees m H G)
    (σ : K →+* L) :
    ChartDegrees m (H.map (Polynomial.mapRingHom σ)) (G.map (Polynomial.mapRingHom σ)) := by
  obtain ⟨hH, hG, dH, dG, hc⟩ := h
  refine ⟨hH.map _, hG.map _, (hH.natDegree_map _).trans dH, (hG.natDegree_map _).trans dG,
    fun i hi => ?_⟩
  simp only [coeff_map, coe_mapRingHom]
  exact ⟨natDegree_map_le.trans (hc i hi).1, congrArg σ (hc i hi).2⟩

/-- The bivariate polynomial equivalence commutes with extension of coefficients. -/
theorem map_bivariate (σ : K →+* L) (H : K[X][X]) :
    MvPolynomial.map σ (Bivariate.equivMvPolynomial K H) =
      Bivariate.equivMvPolynomial L (H.map (Polynomial.mapRingHom σ)) := by
  have he : (MvPolynomial.map σ).comp (Bivariate.equivMvPolynomial K).toRingHom =
      (Bivariate.equivMvPolynomial L).toRingHom.comp (mapRingHom (mapRingHom σ)) := by
    ext <;> simp
  exact RingHom.congr_fun he H

/-- The fibre of the opposite chart at zero commutes with extension of coefficients. -/
theorem map_infinity (σ : K →+* L) (G : K[X][X]) :
    (G.map (Polynomial.mapRingHom σ)).map (Polynomial.evalRingHom 0) =
      (G.map (Polynomial.evalRingHom 0)).map σ := by
  ext i
  simp only [coeff_map, coe_mapRingHom]
  exact eval_zero_map σ (G.coeff i)

end SectionConjecture.LogBound.PlaneAnchor
