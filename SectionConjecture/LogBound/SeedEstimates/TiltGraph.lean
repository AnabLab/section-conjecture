import SectionConjecture.LogBound.JointPlan.Centres.NominatedGraph
import SectionConjecture.LogBound.PeriodFlags.TiltCold
import SectionConjecture.LogBound.SeedEstimates.BandAction

/-!
# The finite graph with its common Tate factor removed

The cold system already includes the twist on the final panel. Remove
that unit on both sides of the graph to use the two original polynomial
transport formulas. No new integral marking is chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction
open PeriodFlags PeriodLemmas.Kummer

attribute [local instance] Clarity.holds etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

namespace CentralPlan.ArithmeticMarking

private theorem opP_twist {J : Type} [Fintype J] [DecidableEq J] (L : Region)
    (c : ℤ_[2]ˣ) (M : GL J ℤ_[2]) (x : Columns J L) :
    opP L (c • M).val x =
      (Units.map (PadicInt.toZModPow (p := 2) L.len).toMonoidHom c).val • opP L M.val x := by
  have eq : dropP L (c • M).val =
      (Units.map (PadicInt.toZModPow (p := 2) L.len).toMonoidHom c).val • dropP L M.val := by
    apply Matrix.ext
    intro i j
    exact _root_.map_mul (PadicInt.toZModPow L.len) c.val (M.val i j)
  rw [opP_eq, opP_eq, op_apply, op_apply, eq, Matrix.smul_mulVec]

/-- A common unit cancels on the entire graph, including its domain. -/
private theorem cancel_graph_twist {h d R : ℕ} {W : FI} {u : Restriction W h d R}
    (l t : u.Basis) (L : Region) (c : ℤ_[2]ˣ)
    {M M' : GL W.α ℤ_[2]} {T T' : GL (PeriodFlags.Ix h d R) ℤ_[2]}
    (hM : M = c • M') (hT : T = c • T')
    (graph : ∀ x y, t.readsAt L (opP L M.val x) (opP L T.val y) ↔ l.readsAt L x y) :
    ∀ x y, t.readsAt L (opP L M'.val x) (opP L T'.val y) ↔ l.readsAt L x y := by
  intro x y
  have hxy := graph x y
  rw [hM, hT, opP_twist, opP_twist, t.twist_read] at hxy
  exact hxy

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {H : Hall} {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {r : Pass D.1 H}
    {p : CentralPlan ok D ((tilt (jetSum (R := R) U V) R).pull r) F s}
    (a : p.ArithmeticMarking) {m n : ℕ}

section Matrix

variable {J : Type} [Fintype J] [DecidableEq J] (b : Module.Basis J ℤ (a.adjusted m n))
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w))

/-- The comparison matrix used with the untwisted output action. -/
def untiltedMatrix : GL J ℤ_[2] :=
  ((scale 2 (r.sendLift v w q))⁻¹ ^ R)⁻¹ • a.markedMatrix b v w q

/-- Restoring the common scalar gives the actual cold transport. -/
theorem markedMatrix_tilt :
    a.markedMatrix b v w q =
      (scale 2 (r.sendLift v w q))⁻¹ ^ R • a.untiltedMatrix b v w q :=
  (smul_inv_smul ((scale 2 (r.sendLift v w q))⁻¹ ^ R) (a.markedMatrix b v w q)).symm

end Matrix

set_option maxHeartbeats 400000 in
/-- The input comparison and the ordinary jet output preserve the joint
read graph in any two integral splittings. -/
theorem tilt_graph {W : FI} (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w))
    (L : Region) (hJ : ((jetSum (R := R) U V).pull r).toArithmeticSystem.Integral) :
    ∀ x y, t.readsAt L (opP L (a.untiltedMatrix b v w q).val x)
        (opP L (hJ.trZ v w q).val y) ↔ l.readsAt L x y :=
  cancel_graph_twist l t L ((scale 2 (r.sendLift v w q))⁻¹ ^ R)
    (a.markedMatrix_tilt b v w q) (tilt_pull_trZ (R := R) r hJ a.output v w q)
    (a.band_graph b u l t hm hu hc v w q L)

end CentralPlan.ArithmeticMarking

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
