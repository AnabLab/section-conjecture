import SectionConjecture.LogBound.PlaneAnchor.SectionAssembly
import SectionConjecture.LogBound.PlaneAnchor.PencilFamily
import SectionConjecture.LogBound.PlaneAnchor.CalibratedLegendre
import SectionConjecture.LogBound.PlaneAnchor.NodalWeights

/-!
# Boundary data for the measured pencil

The regular value is recorded at the base point, independently of the free
coefficients of the pencil. The matrix correcting a local sheet need not be
a deck transformation of the smooth marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily
open scoped Topology unitInterval KaehlerDifferential Kronecker

local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

namespace PlaneChart

/-- Local logarithmic periods on the whole face. The time-zero reading
is in adapted rows. The smooth panel remains in its original marking. -/
structure Boundary (P : PlaneChart S z f) (V : Panel 2 P.star.U.H n)
    (N : Matrix n n ℚ) (U : S.H.Pt → Matrix n n ℂ) : Prop where
  square : N * N = 0
  expansion : ∀ x : P.Y.Pt, x (P.p (MvPolynomial.X none)) = 0 →
    ∃ (B : GL n ℚ) (W : P.Y.Pt → Matrix n n ℂ), W x = U (P.x.pt x) ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧
        ∀ v, Puiseux.q v = y (P.p (MvPolynomial.X none)) →
          ∃ t, P.star.loc.pt (P.star.U.H.loc t) = y ∧
            B.val.map φ * (V.P t).val = (1 + v • N.map φ) * W y

/-- Untwisting the actually marked ray gives the adapted value at its base.
The rows of the pinching map are read in this same marking. -/
structure SectionValues (D : P.ZeroSection) (V : Panel 2 P.star.U.H n)
    (N : Matrix n n ℚ) (U : S.H.Pt → Matrix n n ℂ) (A : S.H.Mark → Matrix n c ℚ) where
  ray : ∀ s, MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) (S.H.eval s)
  collapse : S.H.Mark → Matrix n c ℚ
  change : S.H.Mark → GL n ℚ
  rows : ∀ s, (change s).val * collapse s = A s
  reads : ∀ s, Tendsto (fun i =>
    (1 - (ray s).ray.z i • N.map φ) * ((change s).val.map φ * (V.P ((ray s).lift i)).val))
    (𝓝[>] (0 : I)) (𝓝 (U (S.H.loc s)))

/-- A single rational continuation over the base, normalized at its distinguished
mark. Only the corrected periods, not the choices of coordinates, are continuous. -/
structure Continued (H : Hall) (N : Matrix n n ℚ) (U : H.Pt → Matrix n n ℂ) where
  g : H.Mark → GL n ℚ
  base : g H.zero = 1
  turn : ∀ s, (g s).val * N * (g s).inv = N
  value : H.Mark → GL n ℂ
  eq : ∀ s, (value s).val = (g s).val.map φ * U (H.loc s)
  cont : Continuous (fun s => (value s).val)


/-- Calibrated Legendre correction for all rays of the multiplier edge.
Only the restriction to the strict section requires the arithmetic line. -/
structure Calibration (D : P.ZeroSection) (g : Pass P.star.U.H (LegendreFamily.line E).H)
    (r : ∀ s, MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) (S.H.eval s)) where
  R : Coeff (LegendreFamily.line E).H (Fin 2)
  spec : LegendreFamily.Spec R
  panel : Panel 2 (LegendreFamily.line E).H (Fin 2)
  period : R.P = panel.P
  frame : CurveAnchor.Legendre.Frame panel
  T : GL (Fin 2) ℚ
  sq : (T.val - 1) ^ 2 = 0
  j : Fin 2 → ℚ
  k : Fin 2 → ℚ
  a : ℚ
  basis : IsUnit (LimitColumns.frame j k)
  ne : a ≠ 0
  fix : (T.val - 1) *ᵥ j = 0
  step : (T.val - 1) *ᵥ k = a • j
  W : GL (Fin 2) ℂ
  b : (polyChart S τ).H.A
  res : ∀ u, (T.val - 1).map φ * W.val =
    tatePeriod • (W.val * LimitFrame.leg ((polyChart S τ).H.eval u b))
  scale : S.Aˣ
  invariant : ∀ s, ∃ b : ℂ, W.val *ᵥ (S.H.eval s scale.val • ![-b, 1]) = fun i => (j i : ℂ)
  C : ∀ u : (polyChart S τ).H.Mark,
    MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u) →
    GL (Fin 2) ℚ
  limit : ∀ u : (polyChart S τ).H.Mark,
    ∀ x : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval u),
    Tendsto (fun i => (1 - x.ray.z i • (T.val - 1).map φ) *
      ((C u x).val.map φ * ((R.pull (g.comp D.l)).P (x.lift i)).val))
      (𝓝[>] (0 : I)) (𝓝 W.val)
  inertia : ∀ u x, GeneralLinearGroup.map ψ (C u x) *
    (R.pull (g.comp D.l)).tr _ _ x.inertia =
    GeneralLinearGroup.map ψ T⁻¹ * GeneralLinearGroup.map ψ (C u x)
  paths : ∀ u v x y (p : Path ((polyChart S τ).H.loc u) ((polyChart S τ).H.loc v)),
    GeneralLinearGroup.map ψ (C v y) *
      (R.pull (g.comp D.l)).tr _ _ (x.up y ((polyChart S τ).H.sail ⟦p⟧)) =
      GeneralLinearGroup.map ψ (C u x)
  line : S.H.Mark → Fin 2 → ℚ
  line_ne : ∀ s, line s ≠ 0
  align : ∀ s, (C (D.s.lift s) (sectionRay D.square r s)).val *ᵥ line s = j
  law : ∀ s t p, (((R.pull (g.comp D.l)).toArithmeticSystem.pull D.k).tr _ _
    ((r s).up (r t) p)).val *ᵥ (ψ ∘ line s) = ψ ∘ line t

end PlaneChart
end SectionConjecture.LogBound.PlaneAnchor
