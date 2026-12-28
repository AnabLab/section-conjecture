import SectionConjecture.LogBound.MarkedLimits.AssignedHorizontal
import SectionConjecture.LogBound.TorusCharts.SeriesAt

/-!
# A common branch in the frame of a horizontal path

At a given embedding, pass from the logarithm of the chosen long
root to Taylor coefficients on the scalar neighbourhood. Record the
identities for every lower marking at once.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits.SharedBox

noncomputable section

open SAV Filter Topology AlgebraicGeometry OAI.NumberTheory.Transcendence
open Analytic AV Vertical Projection Projection.Geometry Counterexample.Coordinates
open JointPlan.Centres.PeriodMarking Matrix Division TorusExpansion
attribute [local instance] completedAlgebra PathReadings.base

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ] (ψ : k →ₐ[P.F] ℂ)
    (W : Vertical.Universal (target P) P.a)
    (c : PeriodBoxes.Coordinates P.A (2 * P.a))
    (v : Trace.Space P.a ≃ₗ[ℂ] (model P.A).Lie (base P.F ℂ))
    (D : Module.Basis (Fin (2 * P.a)) k W.E.total.ratLie)
    {N M : ℕ} {reads : Trace.Space P.a → Trace.Space P.a → Prop}

local notation "s₀" => Sp.pt ψ.toRingHom
local notation "e₀" => at_ground P ψ
local notation "B₀" => (Classical.choose (PeriodBoxes.Coordinates.periods c v))
local notation "H₀" => (AGp.extendBasis s₀ D)
local notation "Ω" => omega c v (targetGroup P) e₀ W D
local notation "inv" => inverse c v (targetGroup P) e₀ W D
local notation "ev" => even_two_mul P.a
local notation "graded" => periods ev (fromBox B₀)

variable {O : OriginChart (target P)} {s : W.family.Normalized O}
    {R T : W.family.B k} {n : ℕ}
    {U : TorusCharts.ScalarChart (V := W.family) T (Fin n)}
    (Q : U.Pullback s) (en : 2 * P.a = n)
    (q : O.R →ₐ[k] k) (hq : IsUnit (q Q.d))
    (logs : BoxLogs P.a N M (Classical.choose (PeriodBoxes.Coordinates.periods c v)) reads)

set_option maxHeartbeats 400000 in
/-- The endpoint is a vector in scalar coordinates. The logarithm
uses the algebraic frame of the same horizontal period calculation. -/
def ScalarGerm (x : Fin (2 * P.a) → ℂ) (Z : W.family.B k) : Prop :=
  let : Algebra k ℂ := ψ.toRingHom.toAlgebra
  ∃ (w t : W.E.total.Lie s₀)
      (common : Fin (2 * P.a) → MvPowerSeries (Fin (2 * P.a)) ℂ),
    W.E.total.exp s₀ w = pointAt P ψ W Z ∧
    W.E.total.exp s₀ (N • w) = pointAt P ψ W (T + W.family.map q s.val) ∧
    W.E.total.exp s₀ t = pointAt P ψ W T ∧
    (targetGroup P).d e₀ (W.E.p.d s₀ w) = v logs.rootLog ∧
    (targetGroup P).d e₀ (W.E.p.d s₀ t) = v logs.arcLog ∧
    TorusCharts.ExpandsAt W Q en q hq D (N • w) x common ∧
    (fun j => MvPowerSeries.constantCoeff (common j)) = (H₀).equivFun (N • w) ∧
    ∀ lower, let path := logs.path B₀ lower
      Ω *ᵥ (fun j => (path.numerator j : ℂ)) = M • (H₀).equivFun t ∧
      ∀ j : Fin (2 * P.a / 2),
        (graded *ᵥ (inv *ᵥ (fun k => MvPowerSeries.constantCoeff (common k)))) (holomorphic ev j) =
          path.log false j ∧
        (graded *ᵥ (inv *ᵥ (H₀).equivFun t)) (holomorphic ev j) = path.log true j

set_option maxHeartbeats 400000 in
theorem germ_of_horizontal (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => (U.y i).val)).Etale)
    (hh : Horizontal P ψ W c v D logs R T (T + W.family.map q s.val)) :
    ScalarGerm P ψ W c v D Q en q hq logs (fun j => ψ (Q.values.atPoint q hq (finCongr en j))) R := by
  let : Algebra k ℂ := ψ.toRingHom.toAlgebra
  obtain ⟨w, t, hw, hN, ht, hr, ha, hpath⟩ := hh
  have he : W.E.total.exp (Vertical.base k ℂ) (N • w) =
      W.family.map (Algebra.ofId k ℂ) (T + W.family.map q s.val) := hN
  obtain ⟨common, hseries, hc₀⟩ := TorusCharts.expands_at W Q en q hq D (N • w) het he
  refine ⟨w, t, common, hw, hN, ht, hr, ha, hseries, hc₀, ?_⟩
  intro lower path
  refine ⟨(hpath lower).1, fun j => ?_⟩
  rw [hc₀]
  exact (hpath lower).2 j

end
end SectionConjecture.LogBound.MarkedLimits.SharedBox
