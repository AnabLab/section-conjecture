import SectionConjecture.LogBound.PassiveWindows.Terms

/-!
# A common last change of coordinates for the two operands

Trmean 23–35 and trmark 306–319. The reference and moving operand
are read on one register. A change of coordinates at both outputs
should leave the geometric distance unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.Terms

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks Schanuel.Pairing WindowErrors FinitePanels

local instance : InterpolationSystem := recovery.sky
attribute [local instance] Arch.nonzero

variable {α : Type} {u v : Term α} {P d : ℕ} [NeZero P]
    {r : Regime} {k : ℝ} {c : ProductDisks.Chart r k P d} {p : Factors c}

/-- Postcompose both last gates by the same change of coordinates. -/
theorem geometric_post (a : Terms u v p) (h : a.Q = idG)
    (U : a.X ⇝ a.X) (T : Bool → a.X ⇝ a.X) (hT : ∀ i, T i = a.T i ⨟ U)
    (b : Hall c.F.C (c.Y ◇ p.q.reg)) :
    ({ a with T := T } : Terms u v p).geometric b = a.geometric b := by
  have split : (a.T false ⨟ U) ⨷ (idG : a.S ⇝ a.S) = a.T false ⨷ idG ⨟ U ⨷ idG := by
    rw [par_seq_par, seq_id]
  have ref : run U (run (a.T true) a.y) ⊠ a.s = run (U ⨷ idG) (run (a.T true) a.y ⊠ a.s) := by
    rw [run_par, run_id]
  change dist (run (invG a.j ⨟ (T false ⨷ idG) ⨟ a.j) (centre c.join p.t p.q p.y b).toCell)
      (run a.j (run a.Q (run (T true) a.y) ⊠ a.s)) =
    dist (run (invG a.j ⨟ (a.T false ⨷ idG) ⨟ a.j) (centre c.join p.t p.q p.y b).toCell)
      (run a.j (run a.Q (run (a.T true) a.y) ⊠ a.s))
  rw [hT false, hT true, h, split, run_id, run_id, run_seq, run_seq, run_seq, run_seq, run_seq,
    run_seq, ref, dist_run, dist_run, dist_run]

end
end SectionConjecture.LogBound.PassiveWindows.Terms
