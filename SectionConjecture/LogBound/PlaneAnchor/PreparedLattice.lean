import SectionConjecture.LogBound.PlaneAnchor.PreparedExterior
import SectionConjecture.LogBound.PlaneAnchor.PlacedLabels
import SectionConjecture.LogBound.PlaneAnchor.PlacedLegs
import SectionConjecture.LogBound.PlaneAnchor.PlacedCrossing
import SectionConjecture.LogBound.PlaneAnchor.JoiningRelation
import SectionConjecture.LogBound.PlaneAnchor.SliceLattice
import SectionConjecture.LogBound.PlaneAnchor.CutCollars

/-!
# The terminal lattice of a prepared exterior

For trperiod, Lemma `lem:gen`, C2.5 and C2.16 of #2721. Place the return
legs and prove the relation on a smooth slice before making any radial
sweeps. This gives the dual loops for the sweeps on that very slice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module Smoothing Smoothing.Necks PlaneEquation
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open scoped unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J}
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} {L : PencilFamily y b q}
    {B : Type} [Fintype B] [DecidableEq B] {x : J.Pt}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "F" => analyticPencil (fun _ : ι → ℂ => x.toRingHom) (r.p.ψ ∘ W.a) b
local notation "fam" => localForm (fun _ : ι → ℂ => x.toRingHom) (r.p.ψ ∘ W.a) b
local notation "centre" => ((0 : ι → ℂ), (0 : Terms d → ℂ), (0 : ℂ))

omit [Current] in
/-- The integral component basis fixes the required rational rank before
there is a marked smoothing. -/
theorem RayBasis.component_size [Cell.HBFinite] [BettiMarkingLaws] (M : RayBasis r B x) :
    finrank ℚ ((Cell.single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B := by
  obtain ⟨pc, dim⟩ := r.component_dimension x
  obtain ⟨n, hn, ⟨A⟩⟩ := exterior_basis r x dim
  exact hn.trans ((Fintype.card_fin n).symm.trans
    (Fintype.card_congr (A.α.indexEquiv M.M.α)))

variable [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]
    {M : RayBasis r B x} (P : PreparedExterior r L M)

section Lattice

variable {D : Hall} (V : SchFT D.A) (s : D.Mark)
local notation "Y" => V.pt (D.seat (D.loc s))

set_option maxHeartbeats 400000 in
/-- On any smooth slice carrying the chosen cylinders, construct a pinch
and the common loops dual to its descent basis. -/
theorem PreparedExterior.terminal_lattice [Cell.HBFinite] [BettiMarkingLaws]
    [TracePurity] [Purity] [DecidableEq S.o] [DecidableEq S.a]
    [Smooth V.π] [IsProjective V.π] [GeometricallyConnected V.π]
    (hd : ∀ z, V.π.rdim z = 1)
    {t : ↥P.V} {i : C(Y, total P.window.U fam)} (Z : P.product.Slice t i)
    (c : ∀ j : Option G, ((P.axes.chart j).chart 0).Cylinder F
      centre P.radius P.radius (Node.cone P.radius P.radius)) {log : Option G → ℂ}
    (m : ∀ j : Option G, ((P.axes.chart j).chart 0).Cylinder F t.val P.radius P.radius
      (Node.neck P.radius P.radius (log j))) (hl : ∀ j, (log j).re < 0) :
    let cone := Necks.assemble fun j => (c j).place P.slice.affine
    let neck := Necks.assemble fun j => (m j).place Z.affine
    ∃ (p : Pinch P.slice.old Z.old cone neck (placedNodes c P.slice.affine) waistTime)
      (a : Y) (loops : Loops B Z.old neck waistTime P.exteriors.curve P.exteriors.line
        (fun j => pencilSigns S j = 1) a)
      (basis : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1)) (R : Loops.Descent p.f basis),
      ∀ i l, loopValue (loops.based i) (R.d l) = if l = i then 1 else 0 := by
  intro cone neck
  have : T2Space (r.I.Z.pt (J.seat x)) :=
    T2Space.of_injective_continuous (r.planeView_injective x) (r.planeView x).continuous
  obtain ⟨labels⟩ := cut_labels r x
  have index := AxisDomains.placed_index P.slice P.image rfl labels c
  have collars := P.slice.collars Z c m hl
  have read := P.reads P.radius (by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg P.paths.positive.le])
  obtain ⟨legs, -, -⟩ := P.paths.placed_legs Z.old neck P.exteriors.curve P.exteriors.line
    (fun j a h => (congrArg Z.old
      (P.domains.curve_high P.slice P.image P.exteriors read j a h)).trans (Z.ends (m j) 1).2)
    (fun j a h => (congrArg Z.old
      (P.domains.curve_low P.slice P.image P.exteriors read j a h)).trans
      (Z.ends (m (some j.val)) 1).1)
    (fun j a h => (congrArg Z.old
      (P.domains.line_low P.slice P.exteriors j a h)).trans (Z.ends (m (j.map Subtype.val)) 1).1)
  obtain ⟨conn, dim, -⟩ := r.joining_dimension x
  have : IsProper r.I.J.π := MorphismProperty.of_isPullback (P := @IsProper) r.l.pb
    (show IsProper S.L.π from IsProjective.isProper _)
  have : CompactSpace (r.I.J.pt (J.seat x)) := r.I.J.π.compactSpace_an _
  have reg := (curve_fibre_at r.I.J (J.seat x) dim).2.2.1
  let a := neck (none, waistTime, 1)
  obtain ⟨p, path, mk, -, -, desc, dual⟩ :=
    slice_lattice r x V s hd labels index collars M.M M.component_size P.paths.base
      P.paths.components P.exteriors.curve_eq legs a
      (fun path => P.paths.relation P.exteriors reg dim
        (fun j z => (Z.ends (m j) z).1) _ rfl)
  exact ⟨p, a, M.M.affineLoops P.paths.base P.paths.components waistTime legs path,
    _, desc, dual⟩

end Lattice

omit [Fintype B] in
set_option maxHeartbeats 400000 in
/-- Retain the marked labels, pinch and turn on the same slice. The rim
identity uses the lower seam of the line for every attachment. -/
theorem PreparedExterior.layout (D : RayCut r L x)
    {t : ↥P.V} {i : C(SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
      (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1))), total P.window.U fam)} (Z : P.product.Slice t i)
    (c : ∀ j : Option G, ((P.axes.chart j).chart 0).Cylinder F
      centre P.radius P.radius (Node.cone P.radius P.radius)) {log : Option G → ℂ}
    (m : ∀ j : Option G, ((P.axes.chart j).chart 0).Cylinder F t.val P.radius P.radius
      (Node.neck P.radius P.radius (log j))) (hl : ∀ j, (log j).re < 0)
    (p : Pinch P.slice.old Z.old (Necks.assemble fun j => (c j).place P.slice.affine)
      (Necks.assemble fun j => (m j).place Z.affine) (placedNodes c P.slice.affine) waistTime)
    (same : p.f = D.f)
    (turn : Turn (model L.coeffsAt).sft.π.pt
      (fun t => L.P.star.U.H.seat (L.P.star.U.H.loc (D.path t)))
      (fun z : SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
      (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1))) => z.val) Z.old (Necks.assemble fun j => (m j).place Z.affine)) :
    Nonempty (PinchedLayout r L D M) := by
  have : T2Space (r.I.Z.pt (J.seat x)) :=
    T2Space.of_injective_continuous (r.planeView_injective x) (r.planeView x).continuous
  obtain ⟨labels⟩ := cut_labels r x
  have index := AxisDomains.placed_index P.slice P.image rfl labels c
  obtain ⟨lo, hi, crossing, high, lowSelf, lowLine⟩ :=
    P.domains.placed_crossing P.slice P.image P.paths.positive P.reads c
  refine ⟨⟨_, 0, P.axes, P.domains, P.radius, P.paths, P.O, P.slice.old, Z.old,
    _, _, labels, _, index, P.slice.collars Z c m hl, p, same, turn,
    P.exteriors.curve, P.exteriors.line, P.exteriors.curve_eq, P.exteriors.line_eq,
    ?_, lo, hi, crossing, high, lowSelf, lowLine⟩⟩
  intro j z a ha
  rw [P.exteriors.seam j z a ha]
  exact (Z.ends (m (j.map Subtype.val)) z).1

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
