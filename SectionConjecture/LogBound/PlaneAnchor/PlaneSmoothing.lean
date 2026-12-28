import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.PlaneSection
import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison

/-!
# The smoothing in the full space of plane forms

The projection uses the coefficient on the working chart. The rotation
calculation also needs its geometric origin before the chart was shrunk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open PlaneEquation MvPolynomial

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {d : ℕ} {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

/-- The curve used in the link is the restriction of the universal one.
The Fermat form only needs to be in the smooth open, which can be larger
than the image of the chart carrying the de Rham frame. -/
structure PlaneSmoothing (B : PlaneSection P Y) (A : Plain E (Terms d)) where
  degree : 3 ≤ d
  [smooth : Smooth (universal A).π]
  stiff : BettiStiff (Cell.single (universal A))
  a : Terms d → S.A
  b : Terms d → S.A
  c : Hom P.star.U.H A.H
  coeff : ∀ i, c.ψ (A.X i) = P.star.loc.ψ
    (P.p (C (a i) + X none * C (b i) + X none ^ 2 * X (some i)))
  cart : SFT.Cart (Sp.map c.ψ) B.curve (universal A)
  fermat : A.H.Pt
  equation : form (A.coord fermat) =
    (X 2 : MvPolynomial (Fin 3) ℂ) ^ d + X 0 ^ d - X 1 ^ d

end SectionConjecture.LogBound.PlaneAnchor
