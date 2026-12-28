import SectionConjecture.LogBound.MarkedCharts.PassFrames
import SectionConjecture.LogBound.MarkedCharts.SingleJet
import SectionConjecture.LogBound.PeriodFlags.PathPointsCut
import SectionConjecture.LogBound.SeedEstimates.NominatedJet

/-!
# The nominated jet on the actual frame torsor

For #2720, trmark 7–31, 188–220 and 338–371. Issue one tuple at
the source and carry it to the target on the given path. At the target
use the local tuple for the second chart. These are the same long
tuples for all bands and for all adapted splittings of the restriction.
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
open MarkedCharts MarkedCharts.LevelFactors MarkedCharts.LevelTorsors
open TorusCharts.LevelMarkings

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
/-- An arbitrary frame torsor of the adjusted, twisted input suffices.
Both charts use the very sections on this torsor and the scalar factors.
The two long point markings are compared just once. -/
theorem framed_jet (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (hm : 0 < m)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w))
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (i : (Panel.tate 2 H 0).Map A) (hi : i.β = AbelianPanel.inclusion ℚ (Fin h))
    (hb : CommonBoundary hz B) (hU : PolynomialPower A d U) (hV : PolynomialPower B (R - 1) V)
    (S : PadicSchanuel.Polylogarithm.Shape) (e : S.Y ≃ Fin h) (hd : S.d = R - 1)
    (δ : S.Q → D.1.Aˣ) (hδ : ∀ j, (δ (S.sel (e.symm j)) : D.1.A) = r.ψ (f j))
    (compat : ∀ j k, S.sel (e.symm j) = S.sel (e.symm k) →
      z j (r.lift v) = z k (r.lift v) ∧ z j (r.lift w) = z k (r.lift w))
    (h₂ : IsUnit (2 : D.1.A)) {c : ℕ}
    (g k : PathCoordinates.Mark h (2 ^ (c + 1)) Y)
    (pts : PathPoints g k (GeneralLinearGroup.map (PadicInt.toZModPow (c + 1)) (ha.trZ v w q)).val)
    {T : ArithmeticSystem 2 D.1 W.α} (hT : T.Integral)
    (jet : hT.trZ v w q = (scale 2 (r.sendLift v w q))⁻¹ ^ S.D • a.markedMatrix b v w q)
    {Ξ : Torsor D.1.A (GL W.α (ZMod (2 ^ (c + 1))))}
    (full : IsFrameTorsor hT.onAnchorZ (c + 1) Ξ) :
    let Φ := fun _ : Unit => Ξ
    letI := etale (ι := fun _ : Unit => W.α) Φ δ h₂
    ∃ (start : Frames (family (ι := fun _ : Unit => W.α) Φ δ) (D.1.eval v))
      (carried here : Frames (family (ι := fun _ : Unit => W.α) Φ δ) (D.1.eval w)),
      start (.inl ()) = full.tag.frame v ∧ here (.inl ()) = full.tag.frame w ∧
      (∀ j, EtalePathAction.sol (x := D.1.eval v) (y := D.1.eval w) q (start j) = carried j) ∧
      ∀ (L : Region) (hl : L.len ≤ c + 1) (I X O : FI) (l t : u.Basis),
        let src := singleSource (Z := systems W h d R I X O) (S := S)
          (X := T) (h := hT) (t := w) full δ (D.1.rope w)
        let left := src.chart hl carried (fun _ => g)
        let right := src.chart hl here (fun _ => k)
        t.ingress L I X O (right.path.frame right.path 1 0) =
          NominatedFrames.view (pinCopiesAt S e (Request h d) hd)
            (l.ingress L I X O (left.path.frame left.path 1 0)) left right := by
  intro Φ
  letI := etale (ι := fun _ : Unit => W.α) Φ δ h₂
  obtain ⟨start, carried, here, loc, move, push, tests⟩ := pass_frames
    (ι := fun _ : Unit => W.α) (X := fun _ => T) (h := fun _ => hT) (F := Φ)
    (fun _ => full) δ r v w q h₂ (fun j => S.sel (e.symm j)) f hδ z hz compat
  refine ⟨start, carried, here, (loc ()).1, (loc ()).2, move, ?_⟩
  intro L hl I X O l t src left right
  obtain ⟨hζ, href, hmove, hroot, ratio, -⟩ := tests L.len hl
  have raw : left.raw right =
      bandMatrix L (left.torus.ratio right.torus ^ S.D) (a.markedMatrix b v w q) :=
    single_jet (Z := systems W h d R I X O) (S := S) (X := T) (h := hT)
      (s := v) (t := w) (K := L) full δ (D.1.rope w) q hl carried here (push ())
      (a.markedMatrix b v w q) _ _ jet
      (left.torus.reverse_twist right.torus (scale 2 (r.sendLift v w q)) S.D ratio)
  refine Eq.trans ?_ (NominatedFrames.view_relative _ _ left right _ raw).symm
  exact a.nominated_jet b u l t hm hu hc v w q L I X O ha i hi hb hU hV
    left.path right.path (pts.cut hl) S e hd left.torus right.torus hζ href hmove hroot

end CentralPlan.ArithmeticMarking

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
