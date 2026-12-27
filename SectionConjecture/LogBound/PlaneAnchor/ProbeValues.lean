import SectionConjecture.LogBound.PlaneAnchor.PushedCycles
import OAI.NumberTheory.Transcendence.Geo.Betti.Prism

/-!
# Testing a total class on the marked loops

For a common total class the homotopy identifies its two restrictions.
Injectivity of the pinch then makes the central restriction independent
of the lift of the smooth class. No divisibility of the coefficients is
needed for these comparisons.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {E O X Y T A : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [TopologicalSpace O] [AddCommGroup A]
    {t : I} {p : C(Y, T)} {q : C(X, T)}

namespace Pinch

variable {old : C(O, X)} {near : C(O, Y)} {cone : C(E × I × Circle, X)}
    {neck : C(E × I × Circle, Y)} {node : C(E, X)} (P : Pinch old near cone neck node t)
    (h : p.Homotopic (q.comp P.f))

include h in
/-- Simultaneous restriction, for any additive coefficient group. -/
theorem restrictions (w : cohom A T 1) :
    (pull A p).H 1 w = (pull A P.f).H 1 ((pull A q).H 1 w) := by
  rw [pull_H_homotopic h, pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

include h in
/-- Two total classes have equal restrictions to one end exactly when
they have equal restrictions to the other, even with finite coefficients. -/
theorem restrictions_eq (u v : cohom A T 1) :
    (pull A p).H 1 u = (pull A p).H 1 v ↔ (pull A q).H 1 u = (pull A q).H 1 v := by
  rw [P.restrictions h, P.restrictions h]
  exact (P.exactness A).1.eq_iff

end Pinch

namespace Loops

variable {G B OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}
    (L : Loops B near neck t c j join x) (P : Pinch old near cone neck node t)
    (h : p.Homotopic (q.comp P.f))

include h in
/-- Read the two retained blocks on the same based paths. Each waist
entry vanishes for every total class. -/
theorem probe_values (w : cohom A T 1) :
    (∀ i, loopValue (L.based (.inl i)) ((pull A p).H 1 w) = 0) ∧
    ∀ i, loopValue (L.based (.inr i)) ((pull A p).H 1 w) =
      loopValue ((L.pushed P).based (.inr i)) ((pull A q).H 1 w) := by
  refine ⟨fun i => ?_, fun i => L.probe_read P (P.restrictions h w) _⟩
  rw [P.restrictions h, loopValue_pull, L.pushed_waist P]

end Loops
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
