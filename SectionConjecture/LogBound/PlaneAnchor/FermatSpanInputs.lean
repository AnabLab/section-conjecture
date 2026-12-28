import SectionConjecture.LogBound.PlaneAnchor.FermatFibreSpan
import SectionConjecture.LogBound.PlaneAnchor.FermatRotations

/-!
# The span on one vertical fibre from its geometric inputs

Prefix piece III (part of #2920). `fermat_fibre_span_of_sweeps` puts together
`FermatFibreSpan.fermat_fibre_span`, `FermatRotations.fermat_rotations` and
`FermatRotations.squares_detect`. What is left are the geometric inputs on the Fermat fibre
`X := (universal A).pt (A.H.seat M.fermat)`, stated as hypotheses:
* `j`: the affine chart `z = 1` of the Fermat fibre, from the affine Fermat curve;
* `sweeps`: two loops at the Fermat form whose transports move loops of `X` by maps `ρx`,
  `ρy` of order `d`. The maps commute and restrict along `j` to the rotations `r`, `s`
  (sweeps of the fibre with `swept_stiff`);
* `hinj`: restriction along `j` is injective on `H¹(X, ℚ)`;
* `twist`: the single twist (`FermatTwist.single_twist`);
* `vert` and `leg`, as in `fermat_fibre_span`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatSpanInputs

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily PlaneEquation
open OAI.NumberTheory.Transcendence.Betti RotationLaws FermatGraph FermatFibreSpan

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {d : ℕ} [NeZero d] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

attribute [local instance] VerticalLoops.varPt

omit [Finite ι] in
/-- **The span on one vertical fibre**, from the geometric inputs on the Fermat fibre. -/
theorem fermat_fibre_span_of_sweeps [BettiMarkingLaws] [MetricVelocity.Rules]
    {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A)
    (s : P.star.U.H.Mark)
    (vert : ∃ (U : Set (A.H.Pt × (line E).H.Pt)) (_ : AG.ZO U)
      (e : {x // P.base.pt x = P.base.pt (P.star.U.H.loc s)} ≃ₜ U),
      ∀ x, (e x).val = (M.c.pt x.val, B.g.pt x.val))
    (L : Coeff P.star.U.H (Fin 2))
    (leg : MonodromySpan B.g.pt L.dual.toArithmeticSystem s)
    (j : C(Curve d, (universal A).pt (A.H.seat M.fermat)))
    (sweeps : ∃ (rx ry : Path M.fermat M.fermat)
      (ρx ρy : C((universal A).pt (A.H.seat M.fermat), (universal A).pt (A.H.seat M.fermat))),
      RotLaw (Cell.singleB _ ℚ 1 (universal A)) (trAt M.stiff 1 rx) ρx ∧
      RotLaw (Cell.singleB _ ℚ 1 (universal A)) (trAt M.stiff 1 ry) ρy ∧
      (∀ a, (⇑ρx)^[d] a = a) ∧ (∀ a, (⇑ρy)^[d] a = a) ∧ (∀ a, ρx (ρy a) = ρy (ρx a)) ∧
      (∀ q, ρx (j q) = j (rot d 1 0 q)) ∧ (∀ q, ρy (j q) = j (rot d 0 1 q)))
    (hinj : ∀ c : cohom ℚ ((universal A).pt (A.H.seat M.fermat)) 1,
      (∀ (q₀ : Curve d) (q : Path q₀ q₀), loopValue (q.map j.continuous) c = 0) → c = 0)
    (twist : ∃ γ : Path M.fermat M.fermat, ∀ w,
      M.stiff.tr ℚ 1 ((Path.Homotopic.Quotient.mk γ).map A.H.seat) w = w ↔
        loopValue ((square d 0 0).map j.continuous) (Cell.singleB _ ℚ 1 (universal A) w) = 0) :
    ∃ t, FibreSpan P.base (B.X.tensor L.dual).toArithmeticSystem t := by
  obtain ⟨rx, ry, ρx, ρy, hx, hy, ox, oy, hc, hjx, hjy⟩ := sweeps
  obtain ⟨ox', oy', comm, detect⟩ := FermatRotations.fermat_rotations j hx hy ox oy hc hjx hjy
    (FermatRotations.squares_detect j hinj)
  exact fermat_fibre_span M s vert L leg _ rx ry (Nat.pos_of_ne_zero (NeZero.ne d)) ox' oy' comm
    detect twist

end SectionConjecture.LogBound.PlaneAnchor.FermatSpanInputs
