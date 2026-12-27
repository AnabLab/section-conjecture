import SectionConjecture.LogBound.PlaneAnchor.MarkedPeriods
import SectionConjecture.LogBound.PlaneAnchor.MarkedPinch

/-!
# The positive turn in the marked plane period matrix

Use a path of marks lying above the given circular turn. The angular
tracks are specified separately for each boundary. The matrix used here
is the one attached to the actual affine representatives, even before
proving that their projective lifts are a basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry PlaneAnchor.Smoothing Necks
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H : Hall} {G B O OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    (P : MarkedPlane H (G ⊕ B ⊕ G))
    {s r : H.Mark} {x : P.X.pt (H.seat (H.loc s))}
    {near : C(O, P.X.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, P.X.pt (H.seat (H.loc s)))}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]

/-- The unipotent factor for untwisting the marked periods. The loops
are required to be dual only at the initial mark. -/
theorem oneTurn_of_cylinders (L : Loops B near neck t c j join x)
    (hi : Function.Injective near) (rel : L.Relation)
    (dual : ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 P.X (P.m.b s l)) =
      if l = i then 1 else 0)
    (γ : Path s r) (e : H.loc s = H.loc r)
    (T : Turn P.X.π.pt (fun u => H.seat (H.loc (γ u))) (fun y => y.val) near neck) :
    P.OneTurn (logRows B (Loops.incidence join)) s r :=
  ⟨e, L.shift P.m hi rel dual γ e T⟩

omit [TopologicalSpace (Option G)] in
/-- Equality on actual period entries for the same marked plane. -/
theorem OneTurn.periods [Geo.Comparison] {N : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℚ}
    (h : P.OneTurn N s r) :
    P.matrix r = (1 + N).map (algebraMap ℚ ℂ) * P.matrix s := by
  obtain ⟨e, he⟩ := h
  exact P.matrix_turn e he

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
