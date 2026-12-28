import SectionConjecture.LogBound.SeedEstimates.PreparedBand
import SectionConjecture.LogBound.SeedEstimates.NominatedJet

/-!
# The active permutation on the two nominated outputs

Trmark 306–319, 372–379. Apply the permutation of the prepared
columns to the quotient and compute its two components in the
specified path coordinates and at the prescribed roots. The same
matrix and Tate unit act on the original input of the marked view.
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
    {p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s}
    (a : p.ArithmeticMarking) {W : FI} {m n : ℕ}
    {C : Type} [AddCommGroup C] {Y : C}

open FlagChanges ShortTranslations

set_option maxHeartbeats 400000 in
/-- The internal kernel change, the last permutation and both output
actions on this actual nominated jet, in the two independent splittings. -/
theorem prepared_jet (b : Module.Basis W.α ℤ (a.adjusted m n))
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
    let M := bandMatrix L (α.ratio β ^ S.D) (a.markedMatrix b v w q)
    let T := bandMatrix L (α.ratio β ^ S.D) (a.output.trZ v w q)
    let N := Columns u.forgotten.α L
    let reset := Equiv.prodCongr T.toEquiv (Equiv.refl N)
    t.ingress L I X O (k.frame k 1 0) =
      NominatedFrames.view (S := S) (Y := Y) (y := y) (pinCopiesAt S e (Request h d) hd)
        (l.ingress L I X O (g.frame g 1 0)) ⟨AddEquiv.refl _, g, α⟩ ⟨M, k, β⟩ ∧
    (∃ (raw : Carries M (l.allowed L) (t.allowed L))
      (j : AddAut N) (f₀ : Columns (PeriodFlags.Ix h d R) L →+ N),
      (∀ x n, t.prepared L (raw.restrict ((l.prepared L).symm (x,n))) = (T x, j n + f₀ x)) ∧
      ∀ x : l.allowed L, ∀ z : N,
        reset (l.jointRead L x, z) = (t.jointRead L (raw.restrict x), z)) ∧
    ∀ x z, (reset (x,z)).2 = z ∧
      fromMonomial (Word L) h d (fun j => (reset (x,z)).1 (.inl j)) =
        (g.frame k (α.ratio β) S.D).act d (fromMonomial (Word L) h d (fun j => x (.inl j))) ∧
      (fun j => (reset (x,z)).1 (.inr j)) =
        TorusActions.copies S (pinCopiesAt S e (Request h d) hd) α β (fun j => x (.inr j)) := by
  intro M T N reset
  refine ⟨a.nominated_jet b u l t hm hu hc v w q L I X O ha i hi hb hU hV g k pts S e hd
    α β hζ href hmove hroot, a.prepared_band b u l t hm hu hc v w q L (α.ratio β ^ S.D), ?_⟩
  intro x z
  refine ⟨rfl, ?_, ?_⟩
  · change fromMonomial (Word L) h d (fun j => T x (.inl j)) = _
    dsimp only [T]
    rw [bandMatrix_apply]
    change fromMonomial (Word L) h d
      ((α.ratio β ^ S.D).val • (fun j => (opP L (a.output.trZ v w q).val x) (.inl j))) = _
    rw [map_smul, show (α.ratio β ^ S.D).val = (α.ratio β).val ^ S.D from rfl]
    simp only [opP_eq, op_apply]
    exact hU.jet_frame r ha i hi a.output (hV.integral_pull r (hb.integral.pull r))
      v w q g k (α.ratio β) S.D pts x
  · change (fun j => T x (.inr j)) = _
    dsimp only [T]
    rw [bandMatrix_apply]
    change (α.ratio β ^ S.D).val •
      (fun j => (opP L (a.output.trZ v w q).val x) (.inr j)) = _
    simp only [show (α.ratio β ^ S.D).val = (α.ratio β).val ^ S.D from rfl, opP_eq, op_apply]
    exact (hb.jet_copies hV r a.output (hU.integral_pull r ha)
      v w q S e hd α β hζ href hmove hroot x).symm

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
