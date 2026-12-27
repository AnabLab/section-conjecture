import SectionConjecture.LogBound.PlaneAnchor.SheetTurns
import SectionConjecture.LogBound.PlaneAnchor.LiftedSheet

/-!
# One system of cycles over a neighbourhood of the face

The exterior representatives and the marking are fixed just once, at
a single lift. The affine tests are local to each parameter, while the
turns and the paths to the initial mark use the common sheet domain.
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

/-- The affine data at one parameter. The rows of the original arcs
are the only period tests. There is no duality assumption at this mark. -/
structure AffineSheet (w : ↥W) (s : D.Mark) where
  L : Z.Placement T w s
  Y : SchFT ℂ
  smooth : Smooth Y.π
  affine : IsAffine Y.X
  k : C(F.fibre w.val.1, Y.pt (Sp.pt (RingHom.id ℂ)))
  m : SFT.Cart (Sp.map (D.eval s)) Y P.V
  h : (Sp.map (D.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (D.eval s)
  gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π)
    ![m.hom.appTop.hom P.x, m.hom.appTop.hom P.y])
  ev : AffineEvaluation (Y := Y) F w.val.1 N k (m.hom.appTop.hom P.x) (m.hom.appTop.hom P.y)
    (m.hom.appTop.hom P.p) (m.hom.appTop.hom P.q) (fun j => m.hom.appTop.hom (P.A j))
  inc : ∀ z, ((P.j.an _).comp (m.an h)) (k z) = L.slice.affine z
  ext : (R.cycles comp curve line).ExteriorRows (Y := Y) C₀ w.val.1 w.val.2
    (m.hom.appTop.hom P.x) (m.hom.appTop.hom P.y) (m.hom.appTop.hom P.p) (m.hom.appTop.hom P.q)
    (fun j => m.hom.appTop.hom (P.A j)) k ((P.j.an _).comp (m.an h)) L.slice.old

open Filter Topology

/-- The sheet hypothesis of CycleBlocks.strip. The paths come from the
lift on one simply connected chart, and the positive turns can be taken
from PlaneChart.sheet_turns. -/
theorem uniform_sheets (base : ∀ z, π (j z) = z.val.1)
    (hz : ∀ e q, C₀.z e q = 1) (rel : C₀.Relation)
    (dual : ∀ i l, loopValue (C₀.based i) (Cell.singleB _ ℚ 1 P.X (P.m.b s₀ l)) =
      if l = i then 1 else 0)
    (mark : S × G × ℂ → ℂ → D.Mark)
    (route : ∀ w : ↥W, ∃ α : Path w₀ w, ∃ δ : Path s₀ (mark w.val.1 w.val.2),
      ∀ t, D.loc (δ t) = loc (α t))
    (sheets : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      ∀ h : (y, z) ∈ W,
        Nonempty (P.AffineSheet R comp curve line Z L₀ C₀ ⟨(y, z), h⟩ (mark y z)))
    (turns : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      ∃ h : (y, z) ∈ W, Z.TurnAt T ⟨(y, z), h⟩ (mark y z) (mark y (z + 1))) :
    let A := R.cycles comp curve line
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Complex.exp (spin * z) = y.2.2 →
      P.Subdivides (k := fun i => (A.row i).size) (mark y z) (fun i => (A.row i).forms y z) ∧
        P.OneTurn (logRows B (Loops.incidence join)) (mark y z) (mark y (z + 1)) := by
  intro A
  filter_upwards [sheets, turns] with y sheet turn
  intro z he
  obtain ⟨h, eq, γ, move⟩ := turn z he
  obtain ⟨M⟩ := sheet z he h
  obtain ⟨α, δ, path⟩ := route ⟨(y, z), h⟩
  let := M.smooth
  let := M.affine
  exact P.lifted_sheet (s := mark y z) (s' := mark y (z + 1)) (T := T)
    (w := ⟨(y, z), h⟩) (Y := M.Y) (k := M.k) R comp curve line base Z L₀ C₀ hz rel dual
    α δ path M.L M.m M.h M.gen M.ev M.inc M.ext γ eq (move M.L)

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
