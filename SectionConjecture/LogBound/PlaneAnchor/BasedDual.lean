import SectionConjecture.LogBound.PlaneAnchor.CutMarking

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H : Hall} {V : SchFT H.A} {s r : H.Mark}
    {X D G B O OJ : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace OJ]
    {x : V.pt (H.seat (H.loc s))}
    {near : C(O, V.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {k : C(D, X)} {W : Set D} {t : I}
    {c : C(↥W, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    (L : Loops B near neck t c j join x)

/-- The same cut basis reads the based loops over the rationals,
with the paths from the auxiliary base point still present. -/
theorem CutBasis.based_dual {f : C(V.pt (H.seat (H.loc s)), X)} {e : H.loc s = H.loc r}
    (b : L.CutBasis (V := V) (s := s) (r := r) f e) :
    ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (b.m.b s l)) =
      if l = i then 1 else 0 := by
  intro i l
  rcases i with i | i | i
  · simpa only [based, Sum.elim_inl, loopValue_conj] using b.waist i l
  · simpa only [based, Sum.elim_inr, Sum.elim_inl, loopValue_conj] using b.component i l
  · simpa only [based, Sum.elim_inr, loopValue_conj] using b.graph i l

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
