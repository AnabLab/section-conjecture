import SectionConjecture.LogBound.PlaneAnchor.AdaptedCollapse
import SectionConjecture.LogBound.PlaneAnchor.ShorterPinch
import SectionConjecture.LogBound.PlaneAnchor.DyadicReadings

/-!
# Return from the short probe to the original smooth endpoint

To test the transported finite class it suffices to have detection
at the original endpoint. Use exactly the integral representatives
returned with its marking and descent.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops.Same

open Module OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {V X Z B Y Y' O G OC OJ : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace O]
    [TopologicalSpace OC] [TopologicalSpace OJ] [TopologicalSpace (Option G)]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    {π : X → V} {β : I → V} {f : C(Y, X)} {g : C(Y', X)}
    {near : C(O, Y)} {near' : C(O, Y')}
    {neck : C(Option G × I × Circle, Y)} {neck' : C(Option G × I × Circle, Y')}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y} {x' : Y'}
    {L : Loops B near neck t c j join x} {L' : Loops B near' neck' t c j join x'}
    (same : L.Same L')
    {old : C(O, Z)} {cone : C(Option G × I × Circle, Z)} {node : C(Option G, Z)}
    (P : Pinch old near cone neck node t) (P' : Pinch old near' cone neck' node t)
    {b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y' 1)} (D : Descent P'.f b)

include same in
/-- The chart class and the path to the far endpoint may depend on
the level. The comparison uses only the central class at that level. -/
theorem restore_dyadic (h : Function.Injective (extendH ℤ ℚ Y' 2))
    (dual : ∀ i l, loopValue (L'.based i) (D.d l) = if l = i then 1 else 0)
    (M : Motion π β f g near near' neck neck') (n : ℕ)
    {u : cohom (ZMod (2 ^ n)) Y 1} {v : cohom (ZMod (2 ^ n)) Z 1}
    {u' : cohom (ZMod (2 ^ n)) Y' 1} (short : u = pullH _ P.f 1 v)
    (read : ∀ {a : Y} {b : Y'} (p : Path a a) (q : Path b b)
      (F : C(I × I, X)), (∀ t w, π (F (t, w)) = β t) →
      (∀ w, F (0, w) = f (p w)) → (∀ w, F (1, w) = g (q w)) →
      (∀ t, F (t, 1) = F (t, 0)) → loopValue p u = loopValue q u') :
    u' = pullH _ P'.f 1 v := by
  refine same.restore P P' short (M.compare same ?_) ?_
  · intro a b p q sq
    obtain ⟨_, F, proj, hp, hq, lo, hi⟩ := sq
    exact read p q F proj hp hq (fun t => (hi t).trans (lo t).symm)
  · exact fun _ _ => dyadic_loop_ext h L'.based b D.d D.smooth dual

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops.Same
