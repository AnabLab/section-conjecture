import SectionConjecture.LogBound.PlaneAnchor.MarkedLabels
import SectionConjecture.LogBound.PlaneAnchor.AffineMarking

/-!
# Dual lattice on a single slice before the radial sweep

For trperiod.tex 1145–1151 and #2721 C2.5, C2.12–16. This is the
input to the sweeps. No positive turn or marked ray is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module Smoothing Smoothing.Necks
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
    {D : Hall} (V : SchFT D.A) (s : D.Mark)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x
local notation "Y" => V.pt (D.seat (D.loc s))
local notation "X" => r.I.Z.pt (J.seat x)

/-- Keep the given component representatives and return legs on the smooth
fibre. Use `CutLabels.bound`, `projective_curve_data`, `CollarInputs.pinch`
and `Loops.marking` as in `affine_marking`. Both readings are on the same
based loops. The integral reading supplies `Product.sweeps`, the rational
one supplies `MarkedPlane.uniform_sheets`. -/
theorem slice_lattice [BettiMarkingLaws] [TracePurity] [Cell.HBFinite]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [Smooth V.π] [IsProjective V.π] [GeometricallyConnected V.π]
    (hd : ∀ z, V.π.rdim z = 1)
    {O T : Type} [TopologicalSpace O] [CompactSpace O] [TopologicalSpace T]
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)} {t : I}
    (labels : CutLabels r x) (index : ∀ i, node i = r.I.i.an pt (labels.nodes i))
    (inputs : CollarInputs old near cone neck node t)
    {R U : Set (r.I.C.pt pt)} (M : ComponentBasis B R)
    (size : finrank ℚ ((Cell.single r.I.C).HB pt ℚ 1) = Fintype.card B)
    (hx : M.x ∈ U) (hw : ∀ i u, M.q i u ∈ U)
    {c : C(↥U, O)} {j : C(T, O)} {join : G → Prop} [DecidablePred join]
    (outside : ∀ z, old (c z) = (r.I.c ≫ r.I.π).an pt z.val)
    (legs : ∀ i, ReturnLegs near neck c j join i 1 1 1 1) (a : Y)
    (rel : ∀ b : ∀ y, Path a y, (M.affineLoops hx hw t legs b).Relation) :
    ∃ (P : Pinch old near cone neck node t) (b : ∀ y, Path a y)
      (m : Marking D (G ⊕ B ⊕ G) (Cell.single V) 1),
      let L := M.affineLoops hx hw t legs b
      m.Lattice ∧ (∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
        if l = i then 1 else 0) ∧
      ∃ R : Loops.Descent P.f ((m.b s).map (Cell.singleB _ ℚ 1 V)),
        ∀ i l, loopValue (L.based i) (R.d l) = if l = i then 1 else 0 := by
  obtain ⟨hv, sep, path, reg, top, -⟩ := projective_curve_data V hd (D.seat (D.loc s))
  let : IsProper V.π := IsProjective.isProper _
  let := V.π.compactSpace_an (D.seat (D.loc s))
  obtain ⟨⟨n⟩, fin, bound⟩ := CutLabels.bound r x labels size
  have nodes : node = ⟨fun i => r.I.i.an pt (labels.nodes i),
      continuous_of_discreteTopology⟩ := ContinuousMap.ext index
  rw [← nodes] at n
  obtain ⟨P⟩ := inputs.pinch n.regX reg
  let base := PathConnectedSpace.somePath a
  let L := M.affineLoops hx hw t legs base
  have read (i l : B) : (1 : Matrix B B ℤ) i l =
      loopValue ((L.arc i).map continuous_subtype_val) (M.α l) := by
    rw [M.read, loopValue_congr (p := (L.arc i).map continuous_subtype_val) (q := M.q i)
      (fun _ => rfl)]
  obtain ⟨m, lat, -, dual, descent⟩ := L.marking hv inputs P n bound top
    (ContinuousMap.subtypeVal U) outside M.α read (rel base)
  exact ⟨P, base, m, lat, dual, descent⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
