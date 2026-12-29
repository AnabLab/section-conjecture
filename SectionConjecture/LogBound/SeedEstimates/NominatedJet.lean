import SectionConjecture.LogBound.JointPlan.Centres.NominatedMatrix
import SectionConjecture.LogBound.PeriodFlags.DivisionRoute
import SectionConjecture.LogBound.PeriodFlags.TorusCopies
import SectionConjecture.LogBound.SeedEstimates.BandAction

/-!
# The arithmetic jet in the nominated frames

For #2720, trmark 7–31. Use the same route, the same digit band and
the same integral marking on both projections. On the abelian side the
geometric inputs concern only the origin and the cycle records. On the
scalar side they concern transport of the selected Kummer roots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.NominatedFrames

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PadicSchanuel
open MarkedWires

/-- Transporting the raw coordinates of both charts by the same
identification does not change the view. Only the relative matrix acts. -/
theorem view_relative {Z : Systems} {L : Region} {h d : ℕ}
    {S : Polylogarithm.Shape} {A F J : Type} [AddCommGroup A] [Field F]
    {Y : A} {y : S.Q → Fˣ} (E : Z.duplicate.α ≃ J × S.Pin)
    (D : Ingress Z L h d) (r a : Chart Z L h S Y y)
    (M : AddAut (Columns Z.moving.α L)) (he : r.raw a = M) :
    view E D r a = view (S := S) (Y := Y) (y := y) E D
      ⟨AddEquiv.refl _, r.path, r.torus⟩ ⟨M, a.path, a.torus⟩ := by
  subst M
  rfl

end SectionConjecture.LogBound.NominatedFrames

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
    {p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s}
    (a : p.ArithmeticMarking) {W : FI} {m n : ℕ}
    {C : Type} [AddCommGroup C] {Y : C}

set_option maxHeartbeats 400000 in
/-- Both endpoints use their own integral splittings. Their raw comparison
is the reduction of the marked input matrix with the common Tate factor.
The right hand side is the nominated view of the original restriction. -/
theorem nominated_jet (b : Module.Basis W.α ℤ (a.adjusted m n))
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
        ⟨bandMatrix L (α.ratio β ^ S.D) (a.markedMatrix b v w q), k, β⟩ := by
  refine l.view_of_matrices L t I X O (S := S) (pinCopiesAt S e (Request h d) hd)
    (a.markedMatrix b v w q) (a.output.trZ v w q) g k α β ?_ ?_ ?_
  · exact a.band_graph b u l t hm hu hc v w q L
  · intro x
    simp only [opP_eq, op_apply]
    exact hU.jet_frame r ha i hi a.output (hV.integral_pull r (hb.integral.pull r))
      v w q g k (α.ratio β) S.D pts x
  · intro x
    simp only [opP_eq, op_apply]
    exact hb.jet_copies hV r a.output (hU.integral_pull r ha)
      v w q S e hd α β hζ href hmove hroot x

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
