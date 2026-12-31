import SectionConjecture.LogBound.LegendreBlock.CMFibreAction
import SectionConjecture.LogBound.LegendreBlock.CMHodgeGeneric
import SectionConjecture.LogBound.LegendreBlock.CMMarked
import SectionConjecture.LogBound.LegendreBlock.CMNormalized

/-!
# A calibrated CM coefficient with a normalized cusp

Fxstart 10–31. Choose the de Rham frame before calibration. At every
mark over the auxiliary parameter, the same rational complex structure
satisfies all field returns and preserves the Hodge line. These two
properties survive the scalar twist used at the cusp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.CMMarked

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily CurveAnchor.Legendre
open PlaneAnchor.PlaneChart.Cubic SeedEstimates.CuspRoute

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

/-- At a chosen CM mark one rational matrix works for all returns.
Its de Rham action preserves the first basis line. -/
def HasCM (V : Coeff (line E).H Ix) : Prop :=
  ∀ s : (line E).H.Mark, LegendreFamily.coord s ^ 2 = -1 →
    ∃ J : LegendreFamily.Square ℚ, J ^ 2 = -1 ∧
      (∀ (φ : ℂ →+* ℂ) (p : ∀ r, φ ((line E).H.loc s r) = (line E).H.loc s r),
        let T := (V.tr s s ((line E).H.via φ p)).val
        J.map (algebraMap ℚ ℚ_[2]) * T = T * J.map (algebraMap ℚ ℚ_[2])) ∧
      ∃ A : LegendreFamily.Sq, J.map (algebraMap ℚ ℂ) * (V.P s).val = (V.P s).val * A ∧
        A 1 0 = 0

/-- Calibrate on the prescribed Hodge frame to get the arithmetic
and period equations of the geometric endomorphism in one marking. -/
theorem exists_cm (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ (X : Panel 2 (line E).H Ix) (V : Coeff (line E).H Ix),
      BettiBranches X ∧ IsLegendre X ∧ LegendreFamily.Spec V ∧
      V.P = X.P ∧ V.toArithmeticSystem = X.toArithmeticSystem ∧ HasCM V := by
  obtain ⟨e, he, hline⟩ := CMHodgeGeneric.exists_hodge_frame
  obtain ⟨X, V, br, hx, spec, per, ar, d, hd, m, u, b, hu, lat, hm, _, hb, hp⟩ :=
    calibrated E e he
  exact ⟨X, V, br, hx, spec, per, ar,
    CMGeometric.calibrated_action (V := V) (e := e) lat hm hd b hu hb hp hline⟩

/-- Twisting preserves the same two matrices at each mark. -/
theorem ScalarTwist.cm {V V' : Coeff (line E).H Ix}
    (tw : ScalarTwist V V') (cm : HasCM V) : HasCM V' := by
  intro s hs
  obtain ⟨J, sq, stable, A, cmp, upper⟩ := cm s hs
  exact ⟨J, sq, fun φ p => tw.intertwine (stable φ p), A, tw.compare cmp, upper⟩

variable [Current] {D U : Hall} {x : D.Pt} {e : Edge D.A U.A}
    {Z : Panel 2 (line E).H Ix} {V : Coeff (line E).H Ix}
    {F : CurveAnchor.Legendre.Frame Z}
    {f : Pass U (line E).H} {C : Coordinate e f}

/-- The normalized system has both the integral cusp quotient and the
CM matrices. The initial panel supplies the endpoint used for this twist. -/
theorem normalized_cm (br : BettiBranches Z) (leg : IsLegendre Z)
    (spec : LegendreFamily.Spec V) (per : V.P = Z.P)
    (ar : V.toArithmeticSystem = Z.toArithmeticSystem) (cm : HasCM V)
    (Q : Endpoint C F x) (hC : e.base C.u = 1) (le : E ≤ D.E) :
    ∃ (V' : Coeff (line E).H Ix) (spec' : LegendreFamily.Spec V'),
      ScalarTwist V V' ∧ HasCM V' ∧
      Nonempty (IntegralCusp Q.toCorrected (spec'.good.integral.pull f)) := by
  obtain ⟨_, V', _, _, _, _, _, _, tw, spec', cusp, _⟩ :=
    normalized br leg spec per ar Q hC le
  exact ⟨V', spec', tw, tw.cm cm, cusp⟩

end SectionConjecture.LogBound.LegendreBlock.CMMarked
