import SectionConjecture.LogBound.PlaneAnchor.SheetPlacement
import SectionConjecture.LogBound.PlaneAnchor.ExteriorRows
import SectionConjecture.LogBound.PlaneAnchor.SheetRows

/-!
# The one-sheet period test with an initial marking

At a new lift the input rows only involve the original exterior arcs.
Transport supplies both the duality test and the omitted waist relation.
The product supplies the same closed annuli for this transport, for
the positive turn and for the path integrals.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry PlaneAnchor Node NeckBlocks Smoothing Necks
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {D : Hall} {E B O OC OJ X : Type} [TopologicalSpace (Option E)]
    [DiscreteTopology (Option E)] [TopologicalSpace O] [TopologicalSpace X]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (P : MarkedPlane D (E ⊕ B ⊕ E))
    {s₀ s s' : D.Mark} {t : I} {a : C(OC, O)} {b : C(OJ, O)}
    {join : E → Prop} [DecidablePred join]
    {Y : SchFT ℂ} [Smooth Y.π] [IsAffine Y.X]
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {F : Pencil S G} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Chart.Cuts F A U K r u v}
    {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt} {w₀ w : ↥W}
    {T : H.Product π j V O} {k : C(F.fibre w.val.1, Y.pt (Sp.pt (RingHom.id ℂ)))}

/-- The input duality is at the single initial mark, independently of
the parameter, logarithm and endpoint model of the target sheet. -/
theorem lifted_sheet (R : NeckBlocks A A₀ p g N u v c)
    (comp : B → ArcBlock E B p g) (curve : E → ArcBlock E B p g)
    (line : ∀ i, join i → ArcBlock E B p g) (base : ∀ z, π (j z) = z.val.1)
    (Z : Chart.Cuts.Product.Sheets F R.moving π V P.X loc)
    (L₀ : Z.Placement T w₀ s₀)
    (C₀ : Loops B L₀.slice.old L₀.neck t a b join L₀.x)
    (hz : ∀ e q, C₀.z e q = 1) (rel : C₀.Relation)
    (dual : ∀ i l, loopValue (C₀.based i) (Cell.singleB _ ℚ 1 P.X (P.m.b s₀ l)) =
      if l = i then 1 else 0)
    (α : Path w₀ w) (δ : Path s₀ s) (hδ : ∀ t, D.loc (δ t) = loc (α t))
    (L : Z.Placement T w s)
    (m : SFT.Cart (Sp.map (D.eval s)) Y P.V)
    (h : (Sp.map (D.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (D.eval s))
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π)
      ![m.hom.appTop.hom P.x, m.hom.appTop.hom P.y]))
    (ev : AffineEvaluation (Y := Y) F w.val.1 N k (m.hom.appTop.hom P.x) (m.hom.appTop.hom P.y)
      (m.hom.appTop.hom P.p) (m.hom.appTop.hom P.q) (fun j => m.hom.appTop.hom (P.A j)))
    (inc : ∀ z, ((P.j.an _).comp (m.an h)) (k z) = L.slice.affine z)
    (ext : (R.cycles comp curve line).ExteriorRows (Y := Y) C₀ w.val.1 w.val.2
      (m.hom.appTop.hom P.x) (m.hom.appTop.hom P.y) (m.hom.appTop.hom P.p) (m.hom.appTop.hom P.q)
      (fun j => m.hom.appTop.hom (P.A j)) k ((P.j.an _).comp (m.an h)) L.slice.old)
    (γ : Path s s') (e : D.loc s = D.loc s')
    (turn : Nonempty (Turn P.X.π.pt (fun q => D.seat (D.loc (γ q))) (fun z => z.val)
      L.slice.old L.neck)) :
    let A := R.cycles comp curve line
    P.Subdivides (k := fun i => (A.row i).size) s (fun i => (A.row i).forms w.val.1 w.val.2) ∧
      P.OneTurn (logRows B (Loops.incidence join)) s s' := by
  obtain ⟨C, same, tree, hd⟩ := Z.dual (P := T) (s := s₀) (s' := s) (i := L₀.i) (i' := L.i)
    (x := L₀.x) (x' := L.x) (t := t) (a := a) (b := b) (join := join)
    base α δ hδ L₀.slice L.slice L₀.inc L.inc L₀.d L.d
    P.m C₀ rel dual L.paths
  have angle : ∀ e q, C.z e q = 1 := by rw [← same.angle]; exact hz
  refine P.sheet (s := s) (x := L.x) (near := L.slice.old) (neck := L.neck)
    (y := w.val.1) (τ := w.val.2) (r := r) (F := F) (k := k) R comp curve line
    (fun e => H.windows.window e _ (H.sub (T.sub (Z.sub w))))
    (fun e => (H.below e).le) (fun e => (H.above e).le) L.d m h gen ev C
    (fun _ _ => inc _) angle (ext.components same) ?_ L.slice.old_inj tree hd γ e turn
  intro i
  exact (ext.graphs same angle (fun e r => (L.d e).cylinder.lift (r, 1))
    (fun _ _ => inc _) i).some

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
