import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# Continuing the issued frame across the passive displacement

Trmark 194–212 and 426–433, trwindow 94–115. The arithmetic return
ends at the expansion point. Continue its sheet over a path of marked
points, then follow the corrected ray. The integral return matrix is
computed before the displacement and the same finite frame is carried
to the tip.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

local instance passiveTicketDigit : Digit := ⟨2, Nat.prime_two⟩

variable {Z : Hall} {I : Type} [DecidableEq I] [Fintype I]
    {X : ArithmeticSystem 2 Z I} (h : X.Integral)
    {z a b y : Z.Mark} (q : Z.Route (Z.loc z) (Z.loc a))
    (γ : Path.Homotopic.Quotient a b) (r : Z.Route (Z.loc b) (Z.loc y))

/-- One motion on the marked base, with its actual endpoints. -/
def throughLanding : Z.Route (Z.loc z) (Z.loc y) :=
  q.trans ((Z.sail (γ.map Z.loc)).trans r)

/-- The intervening marked path contributes the identity. -/
theorem throughLanding_tr :
    h.trZ z y (throughLanding q γ r) = h.trZ b y r * h.trZ z a q := by
  apply ArithmeticSystem.Integral.up_injective
  rw [throughLanding, h.up_trZ, map_mul, h.up_trZ, h.up_trZ, X.tr_trans _ a,
    X.tr_trans _ b, X.tr_sail, mul_one]

/-- Follow the very same full sheet at every level. In particular the
initial change of frame can be made once, before continuation. -/
theorem throughLanding_frame (tower : ArithmeticSystem.TorsorFrame h) (n : ℕ)
    (F : GL I ℤ_[2]) :
    (tower.T n).pushSol (ArithmeticSystem.toDigitRing n F)
        ((throughLanding q γ r).sol (tower.frame n z)) =
      r.sol ((Z.sail (γ.map Z.loc)).sol
        ((tower.T n).pushSol (ArithmeticSystem.toDigitRing n F)
          (q.sol (tower.frame n z)))) := by
  let tail : Z.Route (Z.loc a) (Z.loc y) := (Z.sail (γ.map Z.loc)).trans r
  have move := EtalePathAction.sol_comp (x := (Z.loc a).toRingHom)
    (y := (Z.loc y).toRingHom) tail (q.sol (tower.frame n z))
    ((tower.T n).act (ArithmeticSystem.toDigitRing n F)⁻¹).toAlgHom
  rw [throughLanding, Hall.Route.sol_trans, Equiv.trans_apply]
  refine move.symm.trans ?_
  change tail.sol ((tower.T n).pushSol (ArithmeticSystem.toDigitRing n F)
    (q.sol (tower.frame n z))) = _
  unfold tail
  rw [Hall.Route.sol_trans, Equiv.trans_apply]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
