import SectionConjecture.LogBound.PlaneAnchor.CutCollars
import SectionConjecture.LogBound.PlaneAnchor.CurveFibre
import SectionConjecture.LogBound.PlaneAnchor.ExteriorBasis
import SectionConjecture.LogBound.PlaneAnchor.JoiningRelation
import SectionConjecture.LogBound.PlaneAnchor.PlacedLabels
import SectionConjecture.LogBound.PlaneAnchor.PlacedLegs
import SectionConjecture.LogBound.PlaneAnchor.SheetPlacement
import SectionConjecture.LogBound.PlaneAnchor.SliceLattice

/-!
# A lattice on a marked exterior with the prescribed return paths

For trperiod, Lemma `lem:gen`, C2.12–15. The component and graph paths
are fixed on the normalization. Only the basing paths and the dual
marking are chosen separately on the two smooth fibres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
namespace NormalizedPaths

open AlgebraicGeometry CategoryTheory Module Smoothing Smoothing.Necks PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} {A : AxisDomains D} {u : ℝ}
    {N : Type} [Fintype N] [DecidableEq N]
    {M : ComponentBasis N (branchEnds r x ∪ atInfinity r x)}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

/-- Compare integral bases on the component itself. -/
theorem component_size [BettiMarkingLaws] [Cell.HBFinite]
    (M : ComponentBasis N (branchEnds r x ∪ atInfinity r x)) :
    finrank ℚ ((Cell.single r.I.C).HB pt ℚ 1) = Fintype.card N := by
  obtain ⟨pc, dc⟩ := r.component_dimension x
  obtain ⟨n, hn, ⟨A₀⟩⟩ := exterior_basis r x dc
  exact hn.trans ((Fintype.card_fin n).symm.trans
    ((finrank_eq_card_basis A₀.α).symm.trans (finrank_eq_card_basis M.α)))

variable [DecidableEq S.o] [DecidableEq S.a]
    [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]
    {O : Type} [TopologicalSpace O] {D' : Hall}

local notation "X" => r.I.Z.pt (J.seat x)

/-- Data for the initial smooth mark. The three arc equations concern
the actual paths, before applying the exterior maps. -/
structure PlacedLattice (T : A.NormalizedPaths M u) (Y : SchFT D'.A) (s : D'.Mark)
    {old : C(O, X)} {label : Option G × Bool → Circle → O}
    (E : A.Exteriors u old label)
    (near : C(O, Y.pt (D'.seat (D'.loc s))))
    (neck : C(Option G × I × Circle, Y.pt (D'.seat (D'.loc s))))
    (a : Y.pt (D'.seat (D'.loc s))) where
  loops : Loops N near neck waistTime E.curve E.line (fun i => pencilSigns S i = 1) a
  phase : ∀ i z, loops.z i z = 1
  relation : loops.Relation
  basis : Marking D' (G ⊕ N ⊕ G) (Cell.single Y) 1
  lattice : basis.Lattice
  dual : ∀ i l, loopValue (loops.based i) (Cell.singleB _ ℚ 1 Y (basis.b s l)) =
    if l = i then 1 else 0
  component : ∀ i, (loops.arc i).toContinuousMap = (T.component i).toContinuousMap
  curve : ∀ i, (loops.legs i).exteriorArcs.1 = T.curveArc i (legEnd S i)
  line : ∀ i (h : pencilSigns S i = 1),
    (loops.legs i).exteriorArcs.2 = some (T.lineArc ⟨i, h⟩)

variable [BettiMarkingLaws] [TracePurity] [Purity] [Cell.HBFinite]
    [CompactSpace O]

/-- Match the prescribed endpoints to the two marked seams, then choose
the lattice at this particular smooth mark. -/
theorem lattice_of_labels (T : A.NormalizedPaths M u) (Y : SchFT D'.A) (s : D'.Mark)
    [Smooth Y.π] [IsProjective Y.π] [GeometricallyConnected Y.π]
    (hd : ∀ z, Y.π.rdim z = 1)
    {old : C(O, X)} {label : Option G × Bool → Circle → O}
    {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {near : C(O, Y.pt (D'.seat (D'.loc s)))}
    {neck : C(Option G × I × Circle, Y.pt (D'.seat (D'.loc s)))}
    (labels : CutLabels r x) (index : ∀ i, node i = r.I.i.an pt (labels.nodes i))
    (inputs : CollarInputs old near cone neck node waistTime)
    (E : A.Exteriors u old label)
    (high : ∀ i (z : ↥((A.curveDisks u)ᶜ)), z.val = (A.c (A.curve (.inl i))).map u →
      E.curve z = label (i, true) 1)
    (low : ∀ i : {i // pencilSigns S i ≠ 1}, ∀ z : ↥((A.curveDisks u)ᶜ),
      z.val = (A.c (A.curve (.inr i))).map u → E.curve z = label (some i.val, false) 1)
    (ends : ∀ i z, near (label (i, false) z) = neck (i, 0, z) ∧
      near (label (i, true) z) = neck (i, 1, z))
    (a : Y.pt (D'.seat (D'.loc s))) :
    Nonempty (T.PlacedLattice Y s E near neck a) := by
  obtain ⟨legs, curve, line⟩ := T.placed_legs near neck E.curve E.line
    (fun i z hz => (congrArg near (high i z hz)).trans (ends i 1).2)
    (fun i z hz => (congrArg near (low i z hz)).trans (ends (some i.val) 1).1)
    (fun i z hz => (congrArg near (E.seam i 1 z (by simpa using hz))).trans
      (ends (i.map Subtype.val) 1).1)
  obtain ⟨conn, dim, -⟩ := r.joining_dimension x
  have : IsProper r.I.J.π := MorphismProperty.of_isPullback (P := @IsProper) r.l.pb
    (show IsProper S.L.π from IsProjective.isProper _)
  have : CompactSpace (r.I.J.pt pt) := r.I.J.π.compactSpace_an _
  have reg := (curve_fibre_at r.I.J pt dim).2.2.1
  let loops (base : ∀ y, Path a y) :=
    M.affineLoops (W := (A.curveDisks u)ᶜ) T.base T.components waistTime legs base
  have rel (base : ∀ y, Path a y) : (loops base).Relation :=
    T.relation E reg dim (fun i z => (ends i z).1) (loops base) rfl
  obtain ⟨-, base, m, lat, dual, -⟩ := slice_lattice r x Y s hd labels index inputs
    (U := (A.curveDisks u)ᶜ) M (component_size M) T.base T.components E.curve_eq legs a rel
  exact ⟨⟨loops base, fun _ _ => rfl, rel base, m, lat, dual, fun _ => rfl, curve, line⟩⟩

open Node

variable {Y : SchFT D'.A} {s : D'.Mark}
    [Smooth Y.π] [IsProjective Y.π] [GeometricallyConnected Y.π]

local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "par" => (B × (Terms d → ℂ) × ℂ)

set_option maxHeartbeats 400000 in
/-- Use the central slice of this product and the chosen placement of a
smooth fibre. The logarithm and neck parametrization come from that placement. -/
theorem placed_lattice (T : A.NormalizedPaths M u)
    {g : Terms d → ℂ} {U K V : Set par} {ρ : ℝ}
    {Hc : Node.Chart.Cuts F (fun i : Option G => (D.chart i).chart g)
      U K ρ (fun _ => u) (fun _ => u)}
    {f : par → Terms d → ℂ} {C₀ : Completion F U f} {i : C(X, total U f)}
    {P : Hc.Product (fun t : total U f => t.val.1) C₀.j V O}
    {h : (p, g, (0 : ℂ)) ∈ V} (D₀ : P.Slice ⟨(p, g, 0), h⟩ i)
    [T2Space X] (image : ∀ z, (i z).val = ((p, g, 0), r.planeView x z))
    (E : A.Exteriors u D₀.old P.label) (he : e p = x.toRingHom) (read : A.Reads g u)
    {ι : Type} {c : Option G → ℂ} {num : ι → par × ℂ × ℂ → ℂ}
    {R : ∀ j : Option G, Reading ((D.chart j).chart g) p g num u u (c j)}
    {Λ : Set (par × ℂ)} {loc : ↥Λ → D'.Pt} {w : ↥Λ}
    {Z : Node.Chart.Cuts.Product.Sheets F R (fun t : total U f => t.val.1) V Y loc}
    (Q : Z.Placement P w s) (hd : ∀ z, Y.π.rdim z = 1) :
    Nonempty (T.PlacedLattice Y s E Q.slice.old Q.neck Q.x) := by
  let cones : ∀ j : Option G, ((D.chart j).chart g).Cylinder F (p, g, 0) u u (cone u u) :=
    fun j => ((Hc.windows.window j _ (Hc.sub (P.sub h))).central
      (Hc.below j).le (Hc.above j).le rfl).some
  obtain ⟨labels⟩ := cut_labels r x
  have inputs := D₀.collars (L := fun j => spin * w.val.2 + (R j).log w.val.1)
    Q.slice cones (fun j => (Q.d j).cylinder) (fun j => (Q.d j).negative)
  exact T.lattice_of_labels Y s hd labels (placed_index D₀ image he labels cones) inputs E
    (A.curve_high D₀ image E read) (A.curve_low D₀ image E read)
    (fun j z => Q.slice.ends (Q.d j).cylinder z) Q.x

end NormalizedPaths
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
