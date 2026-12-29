import SectionConjecture.LogBound.PlaneAnchor.FermatSweeps
import SectionConjecture.LogBound.PlaneAnchor.SectionProjection
import SectionConjecture.LogBound.PlaneAnchor.VerticalOpen
import SectionConjecture.LogBound.LegendreBlock.Rich

/-!
# The inputs of the joint level anchor from a smoothing

Prefix piece III (part of #2920). `anchor_inputs` gives the hypotheses `projection` and `span`
of `SeedBridge.joint_level_anchor`, for the coefficient `block B.X (B.R.pull B.g)` of a
`PlaneSection B`, from a `PlaneSmoothing M` of it. The vertical fibre comes from
`PlaneSmoothing.vertical` and `VerticalOpen.exists_zo_of_principal`. The Legendre leg comes from
the transverse shifts of `B.spec` (`LegendreBlock.rich`, `Rich.response`). The projection is
`PlaneSection.anchor_inputs`. What remains are three inputs on the Fermat fibre:
* `diag`: the diagonal forms lie in the coefficient open (`good_diagonal`);
* `hinj`: restriction to an affine chart is injective on `H¹` (`fermat_restriction`);
* `twist`: the single twist (`FermatTwist.single_twist`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic PeriodBounds
open MarkedSystems IteratedPeriods GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence.Betti
open CurveAnchor LegendreFamily PlaneEquation FermatTwist FermatGraph FermatSweeps

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {d : ℕ} [NeZero d] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : PlaneChart S z F} {Y : Panel 2 S.H n}

attribute [local instance] VerticalLoops.varPt

/-- **Projection and span for the joint level anchor**, from a smoothing of the plane section
and the three inputs on its Fermat fibre. -/
theorem anchor_inputs [BettiMarkingLaws] [MetricVelocity.Rules] (hz : Charted E z)
    {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A)
    (diag : ∀ a : Fin 3 → ℂ, (∀ i, a i ≠ 0) → diagCoeff d a ∈ A.good)
    (hinj : ∀ j : C(Curve d, Fib A M.fermat),
      (∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val)) →
      ∀ c : cohom ℚ (Fib A M.fermat) 1,
        (∀ (q₀ : Curve d) (q : Path q₀ q₀), loopValue (q.map j.continuous) c = 0) → c = 0)
    (twist : ∀ j : C(Curve d, Fib A M.fermat),
      (∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val)) →
      ∃ γ : Path M.fermat M.fermat, ∀ w,
        M.stiff.tr ℚ 1 ((Path.Homotopic.Quotient.mk γ).map A.H.seat) w = w ↔
          loopValue ((square d 0 0).map j.continuous)
            (Cell.singleB _ ℚ 1 (universal A) w) = 0) :
    AtProjection Y (PlaneChart.induction S z F hz P) (block B.X (B.R.pull B.g)) ∧
      ∃ s, FibreSpan P.base (block B.X (B.R.pull B.g)).toArithmeticSystem s := by
  let s := P.star.U.H.zero
  obtain ⟨Q, e, he⟩ := M.vertical (P.base.pt (P.star.U.H.loc s))
  obtain ⟨U, hU, e', he'⟩ := VerticalOpen.exists_zo_of_principal A Q e
  obtain ⟨t, ht⟩ := fermat_fibre_span_of_charts M s
    ⟨U, hU, e', fun x => (he' x).trans (he x)⟩ (B.R.pull B.g)
    ((LegendreBlock.rich B.spec.crossed).dual.response B.g s) diag hinj twist
  exact B.anchor_inputs hz ht

end SectionConjecture.LogBound.PlaneAnchor.FermatAnchor
