import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Read the edge discrepancy after two independent changes of marking. -/
theorem edge_discrepancy {H : Hall} {G : Type} [Group G] (F : Torsor H.A G)
    {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))
    (x : H.Fiber s F) (y : H.Fiber t F) (T u v g : G)
    (h : F.pushSol T (r.sol x) = y) :
    F.pushSol g (r.sol (F.pushSol u x)) = F.pushSol v y ↔ g = v * T * u⁻¹ := by
  have hc : r.sol (F.pushSol u x) = F.pushSol u (r.sol x) := by
    unfold Torsor.pushSol Hall.Route.sol
    erw [EtalePathAction.sol_comp]
  rw [hc, ← h, ← Torsor.pushSol_mul, ← Torsor.pushSol_mul]
  constructor
  · intro e
    rw [← (F.bijective_pushSol (r.sol x)).injective e, mul_inv_cancel_right]
  · rintro rfl
    rw [inv_mul_cancel_right]

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
