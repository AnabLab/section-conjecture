import SectionConjecture.LogBound.SeedEstimates.NominatedJet
import SectionConjecture.LogBound.SeedEstimates.TiltGraph

/-!
# Nominated frames for a jet already carrying its Tate twist

Use the ordinary polynomial and torus formulas on the graph with its
common unit removed. The frame torsor restores the factor once, with
the generator fixed by the Kummer comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction
open AlgebraicGeometry PeriodFlags PathCoordinates TorusActions PeriodLemmas.Kummer

attribute [local instance] Clarity.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {H : Hall} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {f : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (f j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {r : Pass D.1 H}
    {p : CentralPlan ok D ((tilt (jetSum (R := R) U V) R).pull r) F s}
    (a : p.ArithmeticMarking) {W : FI} {m n : ℕ}
    {C : Type} [AddCommGroup C] {Y : C}

set_option maxHeartbeats 400000 in
/-- Use the normalized input matrix with the nominated generator ratio.
When the scalar offset is R this is the reduction of the cold transport. -/
theorem nominated_tilt (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w))
    (L : Region) (I X O : FI)
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (i : (Panel.tate 2 H 0).Map A) (hi : i.β = AbelianPanel.inclusion ℚ (Fin h))
    (hb : CommonBoundary hz B) (hU : PolynomialPower A d U) (hV : PolynomialPower B (R - 1) V)
    (g k : PathCoordinates.Mark h (2 ^ L.len) Y)
    (pts : PathPoints g k (GeneralLinearGroup.map (PadicInt.toZModPow L.len) (ha.trZ v w q)).val)
    (S : PadicSchanuel.Polylogarithm.Shape) (e : S.Y ≃ Fin h) (hd : S.d = R - 1)
    {y : S.Q → ℂˣ} (α β : Endpoint (2 ^ L.len) y)
    (hζ : (β.ζ : ℂ) = fraction 2 L.len tau)
    (href : ∀ j, (β.r (S.sel (e.symm j)) : ℂ) = fraction 2 L.len (z j (r.lift w)))
    (hmove : (cover 2 (1 : H.Aˣ) L.len).Moves (r.sendLift v w q)
      (fraction 2 L.len tau) (α.ζ : ℂ))
    (hroot : ∀ j, (cover 2 (f j) L.len).Moves (r.sendLift v w q)
      (fraction 2 L.len (z j (r.lift v))) (α.r (S.sel (e.symm j)) : ℂ)) :
    t.ingress L I X O (k.frame k 1 0) =
      NominatedFrames.view (S := S) (Y := Y) (y := y) (pinCopiesAt S e (Request h d) hd)
        (l.ingress L I X O (g.frame g 1 0)) ⟨AddEquiv.refl _, g, α⟩
        ⟨bandMatrix L (α.ratio β ^ S.D) (a.untiltedMatrix b v w q), k, β⟩ := by
  have hJ := jetSum_integral_pull (R := R) r hU hV ha (hb.integral.pull r)
  refine l.view_of_matrices L t I X O (S := S) (pinCopiesAt S e (Request h d) hd)
    (a.untiltedMatrix b v w q) (hJ.trZ v w q) g k α β ?_ ?_ ?_
  · exact a.tilt_graph b u l t hm hu hc v w q L hJ
  · intro x
    simp only [opP_eq, op_apply]
    exact hU.jet_frame r ha i hi hJ (hV.integral_pull r (hb.integral.pull r))
      v w q g k (α.ratio β) S.D pts x
  · intro x
    simp only [opP_eq, op_apply]
    exact hb.jet_copies hV r hJ (hU.integral_pull r ha)
      v w q S e hd α β hζ href hmove hroot x

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
