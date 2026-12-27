import SectionConjecture.LogBound.PlaneAnchor.NeckBlocks
import SectionConjecture.LogBound.PlaneAnchor.GraphLegs
import SectionConjecture.LogBound.PlaneAnchor.MarkedRows

/-!
# Reading all the cycles on one sheet

The exterior representatives, the lift of the affine locus and the
logarithmic realizations suffice to read the rows. The waist and crossing
tests are consequences of these data.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.NeckBlocks

open AlgebraicGeometry Smoothing Necks
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {S G E B : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ} {join : E → Prop}
    (D : NeckBlocks A A₀ p g N u v c)
    (comp : B → ArcBlock E B p g) (curve : E → ArcBlock E B p g)
    (line : ∀ i, join i → ArcBlock E B p g)
    {F : Pencil S G} {y : S × G × ℂ} {τ : ℂ} {r : ℝ}
    {Y : SchFT ℂ} {U V P Q : Γ(Y.X, ⊤)} {M : E ⊕ B ⊕ E → Γ(Y.X, ⊤)}
    {k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ)))}
    (ev : AffineEvaluation (Y := Y) F y N k U V P Q M)
    (W : ∀ e, (A e).Window F y r) (hu : ∀ e, ‖u e‖ ≤ r) (hv : ∀ e, ‖v e‖ ≤ r)
    (d : ∀ e, (D.moving e).Realization F y τ)
    {T O OC OJ : Type} [TopologicalSpace T] [TopologicalSpace (Option E)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T))
    {near : C(O, T)} {neck : C(Option E × I × Circle, T)}
    {t : I} {a : C(OC, O)} {b : C(OJ, O)} {x : T}
    [DecidablePred join] (L : Loops B near neck t a b join x)

include ev W hu hv in
/-- The exact pointwise chain data for subdivides_of_loops. Only the
projected readings of the component and return arcs are external inputs. -/
theorem rows (hk : ∀ e q, f (k ((d e).cylinder.lift q)) = neck (e, q))
    (hz : ∀ e q, L.z e q = 1)
    (arc : ∀ i, Clock.RealizesRow (Y := Y) U V P Q M f ((comp i).forms y τ)
      (fun w => pathEval (L.component i) w))
    (legs : ∀ i, (D.cycles comp curve line).GraphLegs (Y := Y) y τ U V P Q M f
      (k ((d (some i)).cylinder.lift (0, 1))) (k ((d (some i)).cylinder.lift (1, 1)))
      (k ((d none).cylinder.lift (0, 1))) (k ((d none).cylinder.lift (1, 1))) (L.legs i)) :
    let Z := D.cycles comp curve line
    (∀ i, 0 < (Z.row i).size) ∧
      ∃ R : ∀ i, Clock.Chain (Y := Y) U V P Q M ((Z.row i).forms y τ),
        (∀ i, (R i).vertex 0 = (R i).vertex (Fin.last (Z.row i).size)) ∧
        ∀ i (w : (cochain ℚ T).E 1), (cochain ℚ T).Cycle w →
          (R i).reading f w = pathEval (L.based i) w := by
  intro Z
  have cross (e : Option E) := (D.moving e).crossing_matches (D.reference e)
    (fun j => (D.agree e j).1) (d e) ev (W e) (hu e) (hv e)
  have graph := Z.graph_rows (Y := Y) (f := f) (y := y) (τ := τ) L
    (fun e => (d e).cylinder) k
    (fun e => (d e).through_piece ev (W e) (hu e) (hv e))
    (fun i => (cross (some i)).1) (cross none).2 legs
  refine L.closed_rows (Y := Y) (f := f) (n := fun i => (Z.row i).size)
    (fun e => (d e).cylinder) (f.comp k) hk hz (fun i => (Z.row i).forms y τ) ?_ arc graph
  intro i
  exact (D.moving (some i)).waist_realizes (D.reference (some i))
    (fun j => (D.agree _ j).2) (d (some i)) ev (W _) (hu _) (hv _) f

end SectionConjecture.LogBound.PlaneAnchor.Node.NeckBlocks

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry PlaneAnchor Node NeckBlocks Smoothing Necks
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H : Hall} {E B O OC OJ : Type} [TopologicalSpace (Option E)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (P : MarkedPlane H (E ⊕ B ⊕ E))
    {s s' : H.Mark} {x : P.X.pt (H.seat (H.loc s))}
    {near : C(O, P.X.pt (H.seat (H.loc s)))}
    {neck : C(Option E × I × Circle, P.X.pt (H.seat (H.loc s)))}
    {t : I} {a : C(OC, O)} {b : C(OJ, O)} {join : E → Prop} [DecidablePred join]
    {Y : SchFT ℂ} [Smooth Y.π] [IsAffine Y.X]
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {F : Pencil S G} {y : S × G × ℂ} {τ : ℂ} {r : ℝ}
    {k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ)))}

/-- The joint sheet test of CycleBlocks.strip from the plane lift, the
actual cylinders and the exterior arc chains. Both conclusions use the
same duality test on the given marking. -/
theorem sheet (D : NeckBlocks A A₀ p g N u v c)
    (comp : B → ArcBlock E B p g) (curve : E → ArcBlock E B p g)
    (line : ∀ i, join i → ArcBlock E B p g)
    (W : ∀ e, (A e).Window F y r) (hu : ∀ e, ‖u e‖ ≤ r) (hv : ∀ e, ‖v e‖ ≤ r)
    (d : ∀ e, (D.moving e).Realization F y τ)
    (m : SFT.Cart (Sp.map (H.eval s)) Y P.V)
    (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π)
      ![m.hom.appTop.hom P.x, m.hom.appTop.hom P.y]))
    (ev : AffineEvaluation (Y := Y) F y N k (m.hom.appTop.hom P.x) (m.hom.appTop.hom P.y)
      (m.hom.appTop.hom P.p) (m.hom.appTop.hom P.q) (fun j => m.hom.appTop.hom (P.A j)))
    (L : Loops B near neck t a b join x)
    (hk : ∀ e q, ((P.j.an _).comp (m.an h)) (k ((d e).cylinder.lift q)) = neck (e, q))
    (hz : ∀ e q, L.z e q = 1)
    (arc : ∀ i, P.ClosedRow m h ((comp i).forms y τ) (fun w => pathEval (L.component i) w))
    (legs : ∀ i, (D.cycles comp curve line).GraphLegs (Y := Y) y τ
      (m.hom.appTop.hom P.x) (m.hom.appTop.hom P.y) (m.hom.appTop.hom P.p) (m.hom.appTop.hom P.q)
      (fun j => m.hom.appTop.hom (P.A j)) ((P.j.an _).comp (m.an h))
      (k ((d (some i)).cylinder.lift (0, 1))) (k ((d (some i)).cylinder.lift (1, 1)))
      (k ((d none).cylinder.lift (0, 1))) (k ((d none).cylinder.lift (1, 1))) (L.legs i))
    (hi : Function.Injective near) (rel : L.Relation)
    (dual : ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 P.X (P.m.b s l)) =
      if l = i then 1 else 0)
    (γ : Path s s') (e : H.loc s = H.loc s')
    (turn : Nonempty (Turn P.X.π.pt (fun q => H.seat (H.loc (γ q))) (fun z => z.val) near neck)) :
    let Z := D.cycles comp curve line
    P.Subdivides (k := fun i => (Z.row i).size) s (fun i => (Z.row i).forms y τ) ∧
      P.OneTurn (logRows B (Loops.incidence join)) s s' := by
  obtain ⟨pos, R, cl, same⟩ := D.rows comp curve line ev W hu hv d
    ((P.j.an _).comp (m.an h)) L hk hz arc legs
  exact ⟨P.subdivides_of_loops m h gen pos R cl L.based dual same,
    P.oneTurn_of_cylinders L hi rel dual γ e turn.some⟩

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
