import SectionConjecture.LogBound.SeedEstimates.PreparedJetSystem
import SectionConjecture.LogBound.SeedEstimates.FramedJet
import SectionConjecture.LogBound.AbelianPanel.DivisionBands

/-!
# A prepared central plan on an actual route

For #2720. The abelian input and its division comparison are supplied
together by `standard_with_division`. The cold vertex belongs to the
plan, and its twisted frame torsor is fixed before choosing either mark.
The frame tuple travels along the route and the division marking along
its projection by the given pass. All bands use these same data.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix Transport JointPlan.Centres JointPlan.Centres.Restriction
open AlgebraicGeometry PeriodFlags PeriodLemmas.Kummer GeometricFamilies AGp Geo
open MarkedCharts MarkedCharts.LevelFactors MarkedCharts.LevelTorsors TorusCharts.LevelMarkings
open AbelianPanel TorusActions

attribute [local instance] Clarity.holds etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

private lemma unit_two (J : Hall) : IsUnit (2 : J.A) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (algebraMap ℚ J.A)

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {H : Hall} {B : Panel 2 H (Unit ⊕ Fin h)}
    {f : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (f j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {r : Pass D.1 H}
    {p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s}
    {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {hg : G.AbVar} {m : G.Mark (base H) (Fin h)} {hm : m.Integral}
    {L : C(H.Mark, E.total.Lie (base H))}
    {hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]

set_option maxHeartbeats 400000 in
/-- The same two frames and the same long marking work for all bands.
The coordinate formula also identifies the image of every solution
on the actual short division cover. -/
theorem PreparedJet.on_route (S : PadicSchanuel.Polylogarithm.Shape) (a : PreparedJet p S.D)
    (A : Standard E Z m.betti L) (hA : A.F.P.toArithmeticSystem.Integral)
    (compare : A.DivisionComparison E Z hg m hm L hL hA)
    (i : (Panel.tate 2 H 0).Map A.F.P) (hi : i.β = AbelianPanel.inclusion ℚ (Fin h))
    (hb : CommonBoundary hz B) (hU : PolynomialPower A.F.P d U) (hV : PolynomialPower B (R - 1) V)
    (e : S.Y ≃ Fin h) (hd : S.d = R - 1)
    (δ : S.Q → D.1.Aˣ) (hδ : ∀ j, (δ (S.sel (e.symm j)) : D.1.A) = r.ψ (f j))
    {c : ℕ}
    {Ξ : Torsor D.1.A (GL a.W.α (ZMod (2 ^ (c + 1))))}
    (full : IsFrameTorsor a.integral.onAnchorZ (c + 1) Ξ)
    (v w : D.1.Mark) (q : D.1.Route (D.1.loc v) (D.1.loc w))
    (compat : ∀ j k, S.sel (e.symm j) = S.sel (e.symm k) →
      z j (r.lift v) = z k (r.lift v) ∧ z j (r.lift w) = z k (r.lift w)) :
    let Φ := fun _ : Unit => Ξ
    letI := etale (ι := fun _ : Unit => a.W.α) Φ δ (unit_two D.1)
    let x := r.lift v
    let y := r.lift w
    let k := divisionMark E m hm Z L hL hg (c + 1) y
    ∃ (g : PathCoordinates.Mark h (2 ^ (c + 1)) (atMark G (E.p.pt _ Z) y)),
      (∀ (l : ℕ) (hl : l ≤ c + 1),
        let e' : 2 ^ (c + 1) = 2 ^ (c + 1 - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
        let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
        ∀ (b : Sol (H.eval x) C.B) z,
          (divisionMark E m hm Z L hL hg l x).point z = C.specialize (map_eval x) b →
          (PathLifts.cut g e' (by positivity) (by positivity)).point z =
            C.specialize (map_eval y) (EtalePathAction.sol (x := H.eval x) (y := H.eval y)
              (r.sendLift v w q) b)) ∧
      ∃ (start : Frames (family (ι := fun _ : Unit => a.W.α) Φ δ) (D.1.eval v))
        (carried here : Frames (family (ι := fun _ : Unit => a.W.α) Φ δ) (D.1.eval w)),
        start (.inl ()) = full.tag.frame v ∧ here (.inl ()) = full.tag.frame w ∧
        (∀ j, EtalePathAction.sol (x := D.1.eval v) (y := D.1.eval w) q (start j) = carried j) ∧
        ∀ (M : Region) (hl : M.len ≤ c + 1) (I X O : FI) (l t : a.u.Basis),
          let src := singleSource (Z := systems a.W h d R I X O) (S := S)
            (h := a.integral) (t := w) full δ (D.1.rope w)
          let left := src.chart hl carried (fun _ => g)
          let right := src.chart hl here (fun _ => k)
          t.ingress M I X O (right.path.frame right.path 1 0) =
            NominatedFrames.view (pinCopiesAt S e (Request h d) hd)
              (l.ingress M I X O (left.path.frame left.path 1 0)) left right := by
  intro Φ x y k
  obtain ⟨g, pts, move⟩ := Standard.DivisionComparison.bands
    E Z hg m hm L hL A hA compare r v w q (c + 1)
  refine ⟨g, move, ?_⟩
  exact a.a.framed_jet a.b a.u a.hm a.allowed a.reads v w q (hA.pull r)
    i hi hb hU hV S e hd δ hδ compat (unit_two D.1) g k pts a.integral (a.transport v w q) full

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
