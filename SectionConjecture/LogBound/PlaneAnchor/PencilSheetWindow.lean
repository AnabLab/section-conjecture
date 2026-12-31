import SectionConjecture.LogBound.PlaneAnchor.WindowRows
import SectionConjecture.LogBound.PlaneAnchor.MatchedSheets
import SectionConjecture.LogBound.PlaneAnchor.PairedTests

/-!
# One exterior with its initial lattice and tests

For trperiod, Lemma `lem:gen`, C2.12–15, keep the placement of the
prescribed exterior loops separate from the choice of affine loops
dual to the new marking. No extension to the central fibre is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry Filter PlaneAnchor Node NeckBlocks Smoothing Necks
open OAI.NumberTheory.Transcendence Betti Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped Topology unitInterval

variable {D : Hall} {E B S G : Type} [TopologicalSpace (Option E)]
    [DiscreteTopology (Option E)] [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (P : MarkedPlane D (E ⊕ B ⊕ E)) {join : E → Prop} [DecidablePred join]
    {p : S} {g : G}

local notation "par" => (S × G × ℂ)
local notation "a₀" => (p, (0 : G), (0 : ℂ))
local notation "a₁" => (p, g, (0 : ℂ))

/-- A single exterior product. The three tests refer to the chosen
representatives, including the second leg precisely at the attachments.
Both fibre comparisons allow changing the dual lattice loops. -/
structure SheetWindow (blocks : CycleBlocks B join a₁ (fun y : par => y.2.2) a₀)
    (mark : par → ℂ → D.Mark) where
  F : Pencil S G
  A : Option E → Chart S G
  A₀ : Option E → Chart S G
  u : Option E → ℂ
  v : Option E → ℂ
  c : Option E → ℂ
  N : (E ⊕ B ⊕ E) → par × ℂ × ℂ → ℂ
  R : NeckBlocks A A₀ p g N u v c
  comp : B → ArcBlock E B p g
  curve : E → ArcBlock E B p g
  line : ∀ i, join i → ArcBlock E B p g
  same : R.cycles comp curve line = blocks
  X : Type
  [topX : TopologicalSpace X]
  O : Type
  [topO : TopologicalSpace O]
  OC : Type
  [topC : TopologicalSpace OC]
  OJ : Type
  [topJ : TopologicalSpace OJ]
  U : Set par
  V : Set par
  K : Set par
  r : ℝ
  π : X → par
  j : C(F.locus U, X)
  base : ∀ z, π (j z) = z.val.1
  H : Chart.Cuts F A U K r u v
  T : H.Product π j V O
  h : a₁ ∈ V
  W : Set (par × ℂ)
  loc : ↥W → D.Pt
  Z : Chart.Cuts.Product.Sheets F R.moving π V P.X loc
  w₀ : ↥W
  s₀ : D.Mark
  L : Z.Placement T w₀ s₀
  t : I
  a : C(OC, O)
  b : C(OJ, O)
  loops : Loops B L.slice.old L.neck t a b join L.x
  phase : ∀ i z, loops.z i z = 1
  relation : loops.Relation
  basis : Marking D (E ⊕ B ⊕ E) (Cell.single P.X) 1
  lattice : basis.Lattice
  dual : ∀ i l, loopValue (loops.based i) (Cell.singleB _ ℚ 1 P.X (basis.b s₀ l)) =
    if l = i then 1 else 0
  hc : ∀ i, ∀ᶠ y in 𝓝 (⟨a₁, h⟩ : ↥V),
    T.ClosedTest N (comp i) y (a.comp (loops.arc i).toContinuousMap)
  hr : ∀ i, ∀ᶠ y in 𝓝 (⟨a₁, h⟩ : ↥V), T.LegTest N (curve i) y (a.comp (loops.legs i).exteriorArcs.1)
  hl : ∀ i hi δ, (loops.legs i).exteriorArcs.2 = some δ →
    ∀ᶠ y in 𝓝 (⟨a₁, h⟩ : ↥V), T.LegTest N (line i hi) y (b.comp δ)
  route : ∀ w : ↥W, ∃ α : Path w₀ w, ∃ δ : Path s₀ (mark w.val.1 w.val.2),
    ∀ t, D.loc (δ t) = loc (α t)
  placements : ∀ w : ↥W, Nonempty (Z.Placement T w (mark w.val.1 w.val.2))
  turns : ∀ᶠ y in 𝓝 a₁, ∀ z, Puiseux.q z = y.2.2 →
    ∃ h : (y, z) ∈ W, Z.TurnAt T ⟨(y, z), h⟩ (mark y z) (mark y (z + 1))
  read : ∀ d : P.LoopCoordinates, ∀ᶠ y in 𝓝 a₁, ∀ τ, Puiseux.q τ = y.2.2 →
    Presentation.SliceData (d.plane P) (d.cart (mark y τ)) F y N
  inc : ∀ d : P.LoopCoordinates, ∀ w : ↥W, let s := mark w.val.1 w.val.2
    ∀ (Q : Z.Placement T w s)
      (k : C(F.fibre w.val.1, (d.loops s).Y.pt (Sp.pt (RingHom.id ℂ)))),
      (∀ z, ((k z).val.evalΓ ((d.cart s).hom.appTop.hom P.x),
        (k z).val.evalΓ ((d.cart s).hom.appTop.hom P.y)) = z.val) →
      ∀ z, ((P.j.an _).comp ((d.cart s).an (d.loops s).h)) (k z) = Q.slice.affine z

attribute [instance] SheetWindow.topX SheetWindow.topO SheetWindow.topC SheetWindow.topJ

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
