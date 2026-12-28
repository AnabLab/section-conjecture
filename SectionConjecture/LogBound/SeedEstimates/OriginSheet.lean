import SectionConjecture.LogBound.SeedEstimates.ArcSheet
import SectionConjecture.LogBound.AbelianPanel.OriginPower

/-!
# The local determination at a lifted torsion origin

The logarithmic increment is read in the unshifted Lie basis, as in
JetChart.marked_arc_increment. Its order and sign are fixed by the
oriented leg, from the chosen lift of the origin to the sampled endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Availability
open PeriodBounds MarkedSystems FormalFlags GeometricFamilies
open AGp Module Matrix Groups
open AbelianPanel PeriodFlags JointPlan.Centres

variable {H J : Hall} {G : AGp (Sp H.E)} {h d R : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} {L₀ : E.total.Lie (base H)}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} {V : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- Reuse the global absolute periods and both local tapes. No identification
of the marked origins on different lifts is required. -/
theorem ArcSheet.of_origin
    (A : Standard E Z m.betti (subtractOrigin E L L₀)) (B : Standard E Z m.betti L)
    (hg : G.AbVar) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (ha : A.support = {i : Fin h | i.val < h / 2}) (hb : B.support = A.support)
    (basis : A.b = B.b) (period : A.Ω = B.Ω)
    (pow : PolynomialPower A.F.P d V)
    (W : Panel 2 H (Request h (R - 1))) (r : Pass J H) (v : EmbeddingReturn J)
    (o : H.Mark) (ho : E.total.exp (base H) L₀ = atMark E.total Z o)
    (ℓ : Fin h → ℂ) (increment : ∀ j, (extendBasis (base H) B.b).equivFun
      (L (r.lift v.y) - L o) j = ℓ j) :
    ArcSheet R A V W r v (originOffset m hm hL o L₀ ho) ℓ := by
  obtain ⟨T, V', _, tb, tΩ, ts, _, _, _, _, left', compare⟩ :=
    A.origin_power B hg hm hL h₀ ha hb basis period pow o ho
  refine ⟨subtractOrigin E L (L o), T, V', tb, tΩ, ts, left', ?_, compare (R := R) W r v⟩
  rw [basis, subtractOrigin_apply]
  exact funext increment

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
