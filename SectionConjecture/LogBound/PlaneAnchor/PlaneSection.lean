import SectionConjecture.LogBound.PlaneAnchor.PlaneProjection
import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# The smooth plane coefficient and its link over the full face

The plane projection and the vertical span for `SeedBridge.joint_level_anchor`
use the same marked smooth plane family before the common level cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily
open scoped Topology

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {n : Type} [Fintype n] [DecidableEq n]

/-- Retain the smooth curve and its marking for the vertical loop calculation.
The multiplier uses the zero-time specialization of the same full chart,
including every free coefficient. -/
structure PlaneSection (P : PlaneChart S z F) (Y : Panel 2 S.H n) where
  curve : SchFT P.star.U.H.A
  [smooth : Smooth curve.π]
  [projective : IsProjective curve.π]
  mark : Marking P.star.U.H n (Cell.single curve) 1
  X : Coeff P.star.U.H n
  transport : mark.DefinesArithmeticTransport X.toArithmeticSystem
  good : X.Good
  wt : X.w = 1
  V : Panel 2 P.star.U.H n
  xP : X.P = V.P
  overlap : MarkedStrip.ConstantChanges V
  strips : ∀ x : P.Y.Pt, x (P.p (MvPolynomial.X none)) = 0 →
    ∃ T : MarkedStrip V x (fun y => y (P.p (MvPolynomial.X none))), ∀ᶠ y in 𝓝 x, ∀ s u,
      P.star.loc.pt (P.star.U.H.loc s) = y → Puiseux.q u = y (P.p (MvPolynomial.X none)) →
      P.star.U.H.loc s = P.star.U.H.loc (T.mark y u)
  R : Coeff (line E).H Ix
  spec : LegendreFamily.Spec R
  L : Panel 2 (line E).H Ix
  rP : R.P = L.P
  frame : CurveAnchor.Legendre.Frame L
  g : Pass P.star.U.H (line E).H
  coord_eq : ∀ a, coord (g.lift a) =
    P.star.U.H.eval a (P.star.loc.ψ (P.p (MvPolynomial.X none)))
  π : Pass (polyChart S τ).H S.H
  hπ : π.ψ = MvPolynomial.C (σ := τ) (R := S.A)
  ρ : P.Y.A →+* (polyChart S τ).A
  hρ : ∀ f, ρ (P.p f) =
    MvPolynomial.aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
      (MvPolynomial.X : τ → MvPolynomial τ S.A) 0) f
  M : Multiplier (Y := P.Y) (P.p (MvPolynomial.X none)) (polyChart S τ).H ρ
  ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth
  h0 : ρ (P.p (MvPolynomial.X none)) = 0
  l : Pass M.star.U.H P.star.U.H
  hl : l.ψ.comp P.star.loc.ψ = M.star.loc.ψ.comp M.i.ψ
  link : Link (M.edge ht h0) (block (X.pull l) (R.pull (g.comp l)))
    (Hom.id (polyChart S τ).H) (Y.pull π)

end SectionConjecture.LogBound.PlaneAnchor
