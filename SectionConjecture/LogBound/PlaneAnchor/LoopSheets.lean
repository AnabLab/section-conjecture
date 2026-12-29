import SectionConjecture.LogBound.PlaneAnchor.SliceEvaluation
import SectionConjecture.LogBound.PlaneAnchor.UniformSheets

/-!
# Read the Cartesian fibre of the chosen representative loops

For trperiod, Lemma `lem:gen`, C2.12–15. The marking may already have
been changed to the dual of the chosen loops. Use its own comparison
map on every exterior row, with the affine evaluation on the same fibre.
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
    {join : E → Prop}
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {F : Pencil S G} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Chart.Cuts F A U K r u v}
    {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt} {w₀ w : ↥W}
    {T : H.Product π j V O}
    (R : NeckBlocks A A₀ p g N u v c) (comp : B → ArcBlock E B p g)
    (curve : E → ArcBlock E B p g) (line : ∀ i, join i → ArcBlock E B p g)
    (Z : Chart.Cuts.Product.Sheets F R.moving π V P.X loc)
    (L₀ : Z.Placement T w₀ s₀) (C₀ : Loops B L₀.slice.old L₀.neck t a b join L₀.x)

/-- Use the coordinates of the Cartesian fibre to identify the
inclusion, then evaluate the exterior at that same inclusion. -/
theorem sheet_of_slice (L : Z.Placement T w s)
    (ev : Presentation.SliceData P (P.cart s) F w.val.1 N)
    (inc : ∀ k : C(F.fibre w.val.1, (P.loops s).Y.pt (Sp.pt (RingHom.id ℂ))),
      (∀ z, ((k z).val.evalΓ ((P.cart s).hom.appTop.hom P.x),
        (k z).val.evalΓ ((P.cart s).hom.appTop.hom P.y)) = z.val) →
      ∀ z, ((P.j.an _).comp ((P.cart s).an (P.loops s).h)) (k z) = L.slice.affine z)
    (rows : ∀ (Y : SchFT ℂ) (x y p q : Γ(Y.X, ⊤)) (A : E ⊕ B ⊕ E → Γ(Y.X, ⊤))
      (k : C(F.fibre w.val.1, Y.pt (Sp.pt (RingHom.id ℂ)))),
      AffineEvaluation (Y := Y) F w.val.1 N k x y p q A →
      ∀ f : C(Y.pt (Sp.pt (RingHom.id ℂ)), P.X.pt (D.seat (D.loc s))),
        (∀ z, f (k z) = L.slice.affine z) →
        (R.cycles comp curve line).ExteriorRows (Y := Y) C₀ w.val.1 w.val.2
          x y p q A k f L.slice.old) :
    Nonempty (P.AffineSheet R comp curve line Z L₀ C₀ w s) := by
  obtain ⟨aff, gen, k, read⟩ := ev
  have eq := inc ⟨k, k.continuous⟩ read.coords
  exact ⟨L, _, (P.loops s).smooth, aff, _, P.cart s, (P.loops s).h, gen, read,
    eq, rows _ _ _ _ _ _ _ read _ eq⟩

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
