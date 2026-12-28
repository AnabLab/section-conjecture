import SectionConjecture.LogBound.AbelianPanel.IntegralFlags
import SectionConjecture.LogBound.JointPlan.Centres.Hodge

/-!
# Using prescribed markings in the integral factorial comparison

Every coefficient structure has the degree filtration as its weight
filtration. Thus the full equality required in the factorial comparison
follows from the two flag identities, without identifying the lifts of
complementary generators.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel.Standard

open JointPlan.Centres JointPlan.Centres.PeriodMarking PeriodFlags

variable {H : Hall} {G : AGp (Sp H.E)} {h d R : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} (A : Standard E Z m.betti L) (e : Even h)
    {V : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- The conclusion is the coefficient input of `CentralPlan.factorial_readings`.
For the data of a prescribed box the two flag hypotheses are supplied by
`panelMark_fixed_flags` at its common and sampled marks. -/
theorem integral_coefficients
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ w j, (extendBasis (base H) A.b).repr w (holomorphic e j) =
      π (E.p.d (base H) w) j)
    (hg : G.AbVar) (hm : m.Integral) (support : A.support = {i : Fin h | i.val < h / 2})
    (pow : PolynomialPower A.F.P d V) (v w : H.Mark) (y : G.Lie (base H))
    (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
    (torsion : n • G.exp (base H) y = 0)
    {sh : MarkedWires.Shape} {J : Ranks.Hodge h d R} (D : HodgeData sh J)
    (common : (V.fiber v).F = (D.coefficient false).F)
    (sample : (V.fiber w).F = (D.coefficient true).F) :
    let p := integralPaths m hm π (E.p.d (base H) (L v)) y lower n hn torsion
    let ℓ := (extendBasis (base H) A.b).equivFun (L w)
    let arc := (p.marking e true).translate ((A.Ω⁻¹).valᵀ *ᵥ ℓ)
    ∀ u, D.coefficient u = ((if u then arc else p.marking e false).coefficients d).mhs := by
  intro p ℓ arc u
  obtain ⟨_, left, right⟩ := A.integral_flags e π adapt hg hm support pow v y lower n hn torsion
  apply Groups.MHS.ext
  · funext k
    exact (D.weight u k).trans (((if u then arc else p.marking e false).coefficients d).weight k).symm
  · cases u with
    | false => exact common.symm.trans left
    | true => exact sample.symm.trans (right w).1

end SectionConjecture.LogBound.AbelianPanel.Standard
