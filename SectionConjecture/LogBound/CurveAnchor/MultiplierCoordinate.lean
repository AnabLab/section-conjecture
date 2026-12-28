import SectionConjecture.LogBound.CurveAnchor.Multiplier
import SectionConjecture.LogBound.CurveAnchor.UnitChart

/-!
# Legendre coordinates on the multiplier edge

Recover the Legendre coordinate after multiplying the edge parameter by a free unit,
with the inverse multiplier as its coordinate unit. This is C2.14 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily

/-- The Legendre coordinate on the original punctured chart extends to
a coordinate on the multiplier edge with unit exactly inverse to δ. -/
theorem coordinate_of_multiplier {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {Y D : AffineChart E} {t : Y.A} {ρ : Y.A →+* D.A}
    (hρ : ∀ r : E, ρ (algebraMap E Y.A r) = algebraMap E D.A r)
    (M : Multiplier (Y := Y) t D.H ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ Y.A) t).Smooth)
    (h0 : ρ t = 0) (hgood : IsUnit (t ^ 2 - 1))
    (star : Y.Away t) (leg : Pass star.U.H (line E).H)
    (hleg : leg.ψ ((line E).X ()) = star.loc.ψ t)
    (l : Pass M.star.U.H star.U.H)
    (hl : l.ψ.comp star.loc.ψ = M.star.loc.ψ.comp M.i.ψ) :
    ∃ H : Coordinate (M.edge ht h0) (leg.comp l), (H.u : M.B.A) * M.δ = 1 := by
  have hg : IsUnit (((M.i.ψ t * M.δ) * 1) ^ 2 - M.δ ^ 2) := by
    simpa only [mul_one, mul_pow, sub_mul, one_mul, map_sub, map_pow, map_one]
      using (hgood.map M.i.ψ).mul (M.free.unit.pow 2)
  refine Coordinate.of_fraction (e := M.edge ht h0) (f := leg.comp l)
    (algebraMap E M.B.A) ?_ ?_ 1 M.δ isUnit_one M.free.unit hg ?_
  · intro x r
    change x (M.r (algebraMap E M.B.A r)) = _
    have hi : M.i.ψ (algebraMap E Y.A r) = algebraMap E M.B.A r := M.i.comm r
    rw [← hi, ← RingHom.comp_apply, M.face, hρ]
    exact x.commutes r
  · intro r
    exact (M.star.loc.comm r).trans ((leg.comp l).comm r).symm
  · change l.ψ (leg.ψ ((line E).X ())) * M.star.loc.ψ M.δ =
      M.star.loc.ψ ((M.i.ψ t * M.δ) * 1)
    rw [hleg, ← RingHom.comp_apply, hl, RingHom.comp_apply, mul_one, map_mul]

end SectionConjecture.LogBound.CurveAnchor.Legendre
