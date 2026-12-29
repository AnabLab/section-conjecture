import SectionConjecture.LogBound.PlaneAnchor.FermatAnchor
import SectionConjecture.LogBound.PlaneAnchor.FermatRestriction
import SectionConjecture.LogBound.PlaneAnchor.FermatTwist
import SectionConjecture.LogBound.PlaneAnchor.FormOpen
import SectionConjecture.LogBound.SeedBridge.JointLevel

/-!
# The joint level anchor from a smoothing on the test plain

Prefix piece III (part of #2920). `FermatAnchor.anchor_inputs` gives the hypotheses
`projection` and `span` of `SeedBridge.joint_level_anchor` from a `PlaneSmoothing M` and three
inputs on the Fermat fibre. When the plain of forms is the test plain (`A.poly = test d E`, as
for the plains of `PlaneEquation.exists_fermat` and `star_curve`), all three are proved:
* `diag` is `PlaneEquation.good_diagonal`;
* `hinj` is `PlaneAnchor.fermat_restriction`;
* `twist` is `FermatTwist.single_twist`.

`anchor_inputs_of_test` records this, and `joint_level_anchor_of_smoothing` feeds it into
`SeedBridge.joint_level_anchor`, so the anchor on the common level cover needs only the smoothing
and the hypotheses of `joint_level_anchor` that are not about the plane section.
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
open OAI.NumberTheory.Transcendence.Groups FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink.Transport

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {d : ℕ} [NeZero d] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : PlaneChart S z F} {Y : Panel 2 S.H n}

attribute [local instance] VerticalLoops.varPt

/-- **Projection and span for the joint level anchor** from a smoothing of the plane section on
the test plain. The three Fermat inputs of `anchor_inputs` are `good_diagonal`,
`fermat_restriction` and `single_twist`. -/
theorem anchor_inputs_of_test [BettiMarkingLaws] [MetricVelocity.Rules] (hz : Charted E z)
    {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A)
    (ht : A.poly = test d E) :
    AtProjection Y (PlaneChart.induction S z F hz P) (block B.X (B.R.pull B.g)) ∧
      ∃ s, FibreSpan P.base (block B.X (B.R.pull B.g)).toArithmeticSystem s :=
  anchor_inputs hz M (fun a ha => good_diagonal A ht M.degree a ha)
    (fun j hj => fermat_restriction M j hj) (fun j hj => single_twist M ht j hj)

/-- **The joint level anchor from a smoothing.** `SeedBridge.joint_level_anchor` for the
coefficient `block B.X (B.R.pull B.g)` of a plane section with a smoothing on the test plain:
its `projection` and `span` come from `anchor_inputs_of_test`. -/
theorem joint_level_anchor_of_smoothing [BettiMarkingLaws] [MetricVelocity.Rules]
    {m : Type} [DecidableEq m] [Fintype m] (V : Panel 2 S.H m)
    (u : (Panel.tate 2 S.H 0).Map Y) (hu : u.Mono) (hi : Complex.I ∈ E) (e : n → ℤ)
    (hY : ∀ s, (Y.fiber s).F = push (Y.P s).val (std e)) (hz : Charted E z)
    (hF : IsUnit (MvPolynomial.aeval (R := S.A)
      (splice (MvPolynomial.X (σ := Terms d) (R := S.A)) 0) F))
    {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A)
    (ht : A.poly = test d E) :
    ∃ (J : Hall) (f : Pass J S.H), f.Pointed ∧ f.ψ.Etale ∧ f.ψ.Finite ∧
      Period.LevelFour (V.pull f).toArithmeticSystem ∧
      Period.LevelFour (Y.pull f).toArithmeticSystem ∧
      ∃ v : (Panel.tate 2 J 0).Map (Y.pull f),
        v.Mono ∧ v.β = u.β ∧ v.dR = u.dR.map f.ψ ∧ Anchor (Y.pull f) :=
  have h := anchor_inputs_of_test hz M ht
  SeedBridge.joint_level_anchor V Y u hu hi e hY P hz hF h.1 h.2

end SectionConjecture.LogBound.PlaneAnchor.FermatAnchor
