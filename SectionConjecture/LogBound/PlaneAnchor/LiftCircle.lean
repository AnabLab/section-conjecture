import SectionConjecture.LogBound.PlaneAnchor.TimePoint
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifting a time curve to the marking cover of the punctured chart

The real parameter records the turn without identifying its endpoints.
The product of the marking space with this parameter retracts onto the
marking space, so the initial mark determines the whole lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) {w : S.H.Mark × ℝ → ℂ} (hw : Continuous w)
    (hw₀ : ∀ a, w a ≠ 0) (hF : ∀ a, evalTime (S.H.loc a.1) (w a) F ≠ 0)
    (v₀ : P.star.U.H.Mark)
    (h₀ : P.star.U.H.loc v₀ = timePoint P (S.H.loc S.H.zero) (w (S.H.zero, 0))
      (hw₀ (S.H.zero, 0)) (hF (S.H.zero, 0)))

include hw h₀

/-- A single marking lifts the whole family, uniquely after fixing its initial value. -/
theorem existsUnique_liftCircle :
    ∃! V : C(S.H.Mark × ℝ, P.star.U.H.Mark), V (S.H.zero, 0) = v₀ ∧
      ∀ a f, P.star.U.H.eval (V a) (P.star.loc.ψ (P.p f)) = evalTime (S.H.loc a.1) (w a) f := by
  have : SimplyConnectedSpace (S.H.Mark × ℝ) := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ℝ
    exact (((ContinuousMap.HomotopyEquiv.refl S.H.Mark).prodCongr e).trans
      (Homeomorph.prodUnique S.H.Mark Unit).toHomotopyEquiv).simplyConnectedSpace
  let p : C(S.H.Mark × ℝ, P.star.U.H.Pt) :=
    ⟨fun a => timePoint P (S.H.loc a.1) (w a) (hw₀ a) (hF a),
      continuous_timePoint P (S.H.loc.continuous.comp continuous_fst) hw hw₀ hF⟩
  obtain ⟨V, ⟨hv, he⟩, hu⟩ :=
    P.star.U.H.covering.existsUnique_continuousMap_lifts p (S.H.zero, 0) v₀ h₀
  refine ⟨V, ⟨hv, fun a f => ?_⟩, fun W hW => ?_⟩
  · have e : P.star.U.H.loc (V a) = p a := congrFun he a
    exact (congrArg (fun q : P.star.U.H.Pt => q (P.star.loc.ψ (P.p f))) e).trans
      (timePoint_apply P (S.H.loc a.1) (w a) (hw₀ a) (hF a) f)
  · exact hu W ⟨hW.1, funext fun a =>
      timePoint_unique P (S.H.loc a.1) (w a) (hw₀ a) (hF a) (P.star.U.H.loc (W a)) (hW.2 a)⟩

/-- Lift the prescribed base and time continuously, keeping the initial marking. -/
theorem liftCircle :
    ∃ V : C(S.H.Mark × ℝ, P.star.U.H.Mark), V (S.H.zero, 0) = v₀ ∧
      ∀ a f, P.star.U.H.eval (V a) (P.star.loc.ψ (P.p f)) = evalTime (S.H.loc a.1) (w a) f :=
  (existsUnique_liftCircle P hw hw₀ hF v₀ h₀).exists

end SectionConjecture.LogBound.PlaneAnchor.Face
