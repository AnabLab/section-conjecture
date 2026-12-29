import SectionConjecture.LogBound.PlaneAnchor.PairedExterior
import SectionConjecture.LogBound.PlaneAnchor.PairedLattice
import SectionConjecture.LogBound.PlaneAnchor.PencilSheetWindow
import SectionConjecture.LogBound.PlaneAnchor.PlacedFibre

/-!
# A sheet window on one of the two products

For trperiod, Lemma `lem:gen`, C2.12–15. Apply the dual lattice
construction to the prescribed paths and read the affine coordinates
on every sheet by the projective inclusion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Cell

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J}
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} {L : PencilFamily y b q}
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
    {m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1}
    {lat : m.Lattice} {u : L.Adjoints W.hd m}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)

variable [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]

variable {s : J.Mark} {g : Terms d → ℂ} {e : (ι → ℂ) → J.Pt}
    {mark ref : ((ι → ℂ) × (Terms d → ℂ) × ℂ) → ℂ → L.P.star.U.H.Mark}

local notation "p" => (J.loc s ∘ y)

open Node.NeckBlocks Smoothing.Exterior
open scoped unitInterval

local notation "eqn" => analyticPencil (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b
local notation "fam" => localForm (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b
local notation "pt" => J.seat (J.loc s)

namespace PairedExterior

variable (F : PairedExterior r L m lat u s g e mark ref)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable {k : Terms d → ℂ} {μ : ((ι → ℂ) × (Terms d → ℂ) × ℂ) → ℂ → L.P.star.U.H.Mark}
    {win : Node.Chart.SeamWindow (analyticPencil (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b)
      (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (F.axes.chart i).chart k) (J.loc s ∘ y) k}
    {D : Node.CutReading (analyticPencil (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b)
      (fun i : Option ((S.o ⊕ S.a) ⊕ Unit) => (F.axes.chart i).chart k) (J.loc s ∘ y) k F.N
      win F.reading_radius (fun _ => F.radius) (fun _ => F.radius) F.cuts.c}

local notation "centre" => (p, k, (0 : ℂ))
local notation "join" => (fun i : G => pencilSigns S i = 1)

private theorem test_congr {α : Type} {a b : α} (h : a = b) (P : α → Prop)
    (hb : P b) : P a := h.symm ▸ hb

set_option maxHeartbeats 400000 in
/-- Realize one set of period blocks. The lattice is chosen at this
product's own initial lift, independently of the other logarithmic sheet. -/
theorem window_of_tests [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    [T2Space (r.I.Z.pt pt)] (sheet : L.P.LogSheet e p k μ)
    (M : MarkedExterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e D μ)
    (agree : ∀ i j, (D.read i).finitePart j centre =
        (F.cuts.right.read i).finitePart j (p, 0, 0) ∧
      (D.read i).slope j centre = (F.cuts.right.read i).slope j (p, 0, 0))
    (read : F.domains.Reads k F.radius)
    {i : C(r.I.Z.pt pt, total win.U fam)} {h : centre ∈ M.V}
    (Z : M.T.Slice ⟨centre, h⟩ i)
    (image : ∀ z, (i z).val = (centre, r.planeView (J.loc s) z))
    (E : F.domains.Exteriors F.radius Z.old M.T.label)
    (comp : B → ArcBlock G B p k) (curve : G → ArcBlock G B p k)
    (line : ∀ j, join j → ArcBlock G B p k)
    (hc : ∀ j, ∀ᶠ v in 𝓝 (⟨centre, h⟩ : ↥M.V), M.T.ClosedTest F.N (comp j) v
      (E.curve.comp (F.paths.component j).toContinuousMap))
    (hr : ∀ j, ∀ᶠ v in 𝓝 (⟨centre, h⟩ : ↥M.V), M.T.LegTest F.N (curve j) v
      (E.curve.comp (F.paths.curveArc j (AxisDomains.NormalizedPaths.legEnd S j))))
    (hl : ∀ j hj, ∀ᶠ v in 𝓝 (⟨centre, h⟩ : ↥M.V), M.T.LegTest F.N (line j hj) v
      (E.line.comp (F.paths.lineArc ⟨j, hj⟩))) :
    let R : Node.NeckBlocks (fun j => (F.axes.chart j).chart k)
      (fun j => (F.axes.chart j).chart 0) p k F.N (fun _ => F.radius) (fun _ => F.radius)
        F.cuts.c := ⟨D.read, F.cuts.right.read, agree⟩
    letI : DecidablePred join := fun j => inferInstanceAs (Decidable (pencilSigns S j = 1))
    Nonempty ((L.measured W.hd m lat u).SheetWindow (R.cycles comp curve line) μ) := by
  intro R
  letI : DecidablePred join := fun j => inferInstanceAs (Decidable (pencilSigns S j = 1))
  have : Smooth (model L.coeffsAt).sft.π := L.smooth
  have : GeometricallyConnected (model L.coeffsAt).sft.π := L.connected
  letI := isCompact_iff_compactSpace.mp M.compact
  obtain ⟨Q⟩ := M.placements M.w₀
  obtain ⟨K⟩ := F.paths.placed_lattice Z image E (congrArg Sol.toRingHom F.base) read Q L.dimension
  refine ⟨{
    F := eqn
    A := fun j => (F.axes.chart j).chart k
    A₀ := fun j => (F.axes.chart j).chart 0
    u := fun _ => F.radius
    v := fun _ => F.radius
    c := F.cuts.c
    N := F.N
    R := R
    comp := comp
    curve := curve
    line := line
    same := rfl
    X := total win.U fam
    O := _
    OC := _
    OJ := _
    U := win.U
    V := M.V
    K := M.K
    r := win.radius
    π := fun t => t.val.1
    j := M.C₀.j
    base := M.C₀.base
    H := M.H
    T := M.T
    h := h
    W := _
    loc := M.loc
    Z := M.Z
    w₀ := M.w₀
    s₀ := μ M.w₀.val.1 M.w₀.val.2
    L := Q
    t := _
    a := E.curve
    b := E.line
    loops := K.loops
    phase := K.phase
    relation := K.relation
    basis := K.basis
    lattice := K.lattice
    dual := K.dual
    hc := fun j => test_congr (K.component j)
      (fun δ => ∀ᶠ v in 𝓝 (⟨centre, h⟩ : ↥M.V),
        M.T.ClosedTest F.N (comp j) v (E.curve.comp δ)) (hc j)
    hr := fun j => test_congr (K.curve j)
      (fun δ => ∀ᶠ v in 𝓝 (⟨centre, h⟩ : ↥M.V),
        M.T.LegTest F.N (curve j) v (E.curve.comp δ)) (hr j)
    hl := fun j hj δ hδ => test_congr (Option.some.inj (hδ.symm.trans (K.line j hj)))
      (fun α => ∀ᶠ v in 𝓝 (⟨centre, h⟩ : ↥M.V),
        M.T.LegTest F.N (line j hj) v (E.line.comp α)) (hl j hj)
    route := M.paths
    placements := M.placements
    turns := M.turns
    read := ?_
    inc := ?_
  }⟩
  · intro a
    obtain ⟨U, hU, -, coord⟩ := sheet
    filter_upwards [F.slices k, hU] with t slices ht τ hτ
    exact slices _ (coord t ht τ hτ) a
  · intro a w z Q' f hcoord
    obtain ⟨j, hj, inc⟩ := M.projective w
    exact M.C₀.placed_fibre L.coeffsAt (a.cart z) (a.loops z).h Q' j hj inc f hcoord

end PairedExterior
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
