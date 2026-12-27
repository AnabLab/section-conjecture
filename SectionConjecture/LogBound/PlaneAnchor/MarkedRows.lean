import SectionConjecture.LogBound.PlaneAnchor.ChainSubdivision
import SectionConjecture.LogBound.PlaneAnchor.NeckChains
import SectionConjecture.LogBound.PlaneAnchor.PlaneSweeps

/-!
# Reading and sweeping one set of marked loops

Use the same loops for the projection of the closed affine chains and
for the sweep on the complete fibre. In particular the arc replacements
in the affine calculation need no homotopy in the local system of marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry PlaneAnchor Smoothing Necks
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
    {Y : SchFT ℂ} (b : SFT.Cart (Sp.map (H.eval s)) Y P.V)
    (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))

/-- A closed affine row with a prescribed reading on the complete fibre. -/
abbrev ClosedRow {l : ℕ} (f : (G ⊕ B ⊕ G) → Fin l → ℝ → ℂ)
    (v : (cochain ℚ (P.X.pt (H.seat (H.loc s)))).E 1 → ℚ) :=
  Clock.RealizesRow (Y := Y) (b.hom.appTop.hom P.x) (b.hom.appTop.hom P.y)
    (b.hom.appTop.hom P.p) (b.hom.appTop.hom P.q) (fun i => b.hom.appTop.hom (P.A i))
    ((P.j.an _).comp (b.an h)) f v

variable [Smooth Y.π] [IsAffine Y.X] {n : G ⊕ B ⊕ G → ℕ}
    {forms : ∀ i, (G ⊕ B ⊕ G) → Fin (n i) → ℝ → ℂ}
    {S T : Type} {F : Node.Pencil S T} {y : S × T × ℂ}
    {C : Option G → Node.Chart S T} {u v ell : Option G → ℂ}

/-- The two sheetwise hypotheses in periods_at_face. The sweep is the
one supplied by PlaneChart.plane_sweeps with the chosen realizations. -/
theorem subdivides_and_turn
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π)
      ![b.hom.appTop.hom P.x, b.hom.appTop.hom P.y]))
    (L : Loops B near neck t c j join x)
    (m : ∀ e, (C e).Cylinder F y (u e) (v e) (Node.neck (u e) (v e) (ell e)))
    (k : C(F.fibre y, P.X.pt (H.seat (H.loc s))))
    (hk : ∀ e q, k ((m e).lift q) = neck (e, q))
    (hz : ∀ e q, L.z e q = 1)
    (rim : ∀ i, P.ClosedRow b h (forms (.inl i))
      (fun w => pathEval ((m (some i)).rimLoop.map k.continuous) w))
    (arc : ∀ a, P.ClosedRow b h (forms (.inr (.inl a))) (fun w => pathEval (L.component a) w))
    (graph : ∀ i, P.ClosedRow b h (forms (.inr (.inr i)))
      (fun w => (L.legs i).rowSum w (pathEval ((m (some i)).through.map k.continuous) w)
        (pathEval ((m none).through.map k.continuous) w)))
    (hi : Function.Injective near) (rel : L.Relation)
    (dual : ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 P.X (P.m.b s l)) =
      if l = i then 1 else 0)
    (γ : Path s r) (e : H.loc s = H.loc r)
    (turn : Nonempty (Turn P.X.π.pt (fun q => H.seat (H.loc (γ q))) (fun a => a.val) near neck)) :
    P.Subdivides s forms ∧ P.OneTurn (logRows B (Loops.incidence join)) s r := by
  obtain ⟨pos, R, cl, same⟩ := L.closed_rows (Y := Y) m k hk hz forms rim arc graph
  obtain ⟨sweep⟩ := turn
  exact ⟨P.subdivides_of_loops b h gen pos R cl L.based dual same,
    P.oneTurn_of_cylinders L hi rel dual γ e sweep⟩

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
