import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking

/-!
# Marking with prescribed affine returns

On the joining line the boundary sum uses the full closed exterior.
The graph legs can be chosen in its affine part, avoiding all poles.
Keep these actual legs for the period rows and for the turn. The
auxiliary basing paths may run through the complete smooth fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module Necks
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

namespace Necks.Loops

variable {O Y G B J OC OJ : Type} [TopologicalSpace O] [TopologicalSpace Y]
    [TopologicalSpace (Option G)] [TopologicalSpace OC] [TopologicalSpace OJ]
    [TopologicalSpace J] [Plots J] {S U : Set J}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}

/-- The waist relation only uses the full joining exterior on its rims.
The domain of the joining legs in L may be a smaller space. -/
theorem relation_of_full_rims [Fintype G] [DecidablePred join]
    [Fintype S] [CompactSpace J] [TracePurity] [Purity]
    (L : Loops B near neck t c j join x)
    (hJ : BettiRegular J) (dim : PureDim J 1) (D : ∀ i : S, Tree.Disk i)
    (rim : ∀ i, Tree.Rim (D i) U) (ho : IsClosed U)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ U ∨ ∃ i, x ∈ (rim i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (rim i).patch (rim j).patch)
    (label : Option {i // join i} ≃ S) (j₀ : C(↥U, O))
    (seam : ∀ a r, near (j₀ ((rim (label a)).boundary r)) =
      neck (a.map Subtype.val, 0, positiveTurn (L.d (a.map Subtype.val)) r)) :
    L.Relation := by
  intro v
  let w := neck.comp (middle t)
  have hw (e) : loopValue (L.waist e) v =
      loopValue (((positiveTurn (L.d e)).map (waistIn e).continuous).map w.continuous) v :=
    latitude_read t w (fun _ _ => rfl) e (positiveTurn (L.d e)) v
  simp only [hw]
  exact Tree.signed_relation hJ dim D rim ho cover apart join label
    (near.comp j₀) neck t w (fun _ _ => rfl) (fun e => positiveTurn (L.d e)) seam v

end Necks.Loops

/-- The component paths and the two kinds of return legs are fixed
before the basing paths. In particular the graph row can use the given
legs directly, with no transports of the endpoint types. -/
def ComponentBasis.affineLoops {G B X Y O OJ : Type} [DecidableEq B]
    [TopologicalSpace (Option G)] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace O] [TopologicalSpace OJ] {R W : Set X}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {c : C(↥W, O)} {j : C(OJ, O)} {join : G → Prop}
    (A : ComponentBasis B R) (hx : A.x ∈ W) (hw : ∀ i u, A.q i u ∈ W)
    (t : I) (legs : ∀ i, ReturnLegs near neck c j join i 1 1 1 1)
    {x : Y} (base : ∀ y, Path x y) : Loops B near neck t c j join x where
  d := fun _ => 1
  y := fun _ => ⟨A.x, hx⟩
  arc i := ⟨⟨fun u => ⟨A.q i u, hw i u⟩, (A.q i).continuous.subtype_mk _⟩,
    Subtype.ext (A.q i).source, Subtype.ext (A.q i).target⟩
  z := fun _ => .const I 1
  legs := legs
  aw _ := base _
  ac _ := base _
  ag _ := base _

variable {X O G B : Type} [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option G)] [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    {H : Hall} {V : SchFT H.A} {s : H.Mark}
    {near : C(O, V.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)} {t : I}
    {join : G → Prop} [DecidablePred join]

/-- Use the original component exterior W and a subset K of the closed
line exterior U for the actual paths. The caller may delete all poles
from both path domains and prescribe the homotopy classes of the returns.
Only the basing paths are chosen here. -/
theorem affine_marking [BettiMarkingLaws] [TracePurity] [Purity] [Cell.HBFinite]
    [CompactSpace O] [DiscreteTopology (Option G)]
    [Smooth V.π] [IsProjective V.π] [GeometricallyConnected V.π]
    (hd : ∀ x, V.π.rdim x = 1) (h : CollarInputs old near cone neck node t)
    {T : Scheme.{0}} (C : SFT T) (p : T.pt ℂ) {k : C(C.pt p, X)}
    (n : Normalization node k) (meets : ∀ e, node e ∈ Set.range k)
    (tree : node none ∈ Set.range (n.π.comp (n.inc false)))
    (fibres : ∀ e, ∃ a b : n.N, ∀ y, n.π y = node e → y = a ∨ y = b)
    (line : n.J ≃ₜ (PSpace.rel (Fin 2) T).pt p) (proj : ProjectiveData p)
    (hc : finrank ℚ ((Cell.single C).HB p ℚ 1) ≤ Fintype.card B)
    {R W : Set (C.pt p)} (A : ComponentBasis B R) (hx : A.x ∈ W)
    (hw : ∀ i u, A.q i u ∈ W)
    {J : Type} [TopologicalSpace J] [Plots J] [CompactSpace J]
    {S U K : Set J} [Fintype S] (hJ : BettiRegular J) (dim : PureDim J 1)
    (D : ∀ i : S, Tree.Disk i) (rim : ∀ i, Tree.Rim (D i) U)
    (ho : IsClosed U)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ U ∨ ∃ i, x ∈ (rim i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (rim i).patch (rim j).patch)
    (label : Option {i // join i} ≃ S)
    (c : C(↥W, O)) (j₀ : C(↥U, O)) (sub : K ⊆ U)
    (hin : ∀ u : W, old (c u) = k u.val)
    (legs : ∀ i, ReturnLegs near neck c (j₀.comp (ContinuousMap.inclusion sub)) join i 1 1 1 1)
    (seam : ∀ a r, near (j₀ ((rim (label a)).boundary r)) =
      neck (a.map Subtype.val, 0, positiveTurn 1 r))
    (x : V.pt (H.seat (H.loc s))) :
    ∃ (P : Pinch old near cone neck node t) (base : ∀ y, Path x y)
      (m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1),
      let L := A.affineLoops hx hw t legs base
      L.Relation ∧ m.Lattice ∧
      (∀ A : ArithmeticSystem 2 H (G ⊕ B ⊕ G), m.DefinesArithmeticTransport A →
        A.Integral ∧ A.BettiIntegral) ∧
      (∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
        if l = i then 1 else 0) ∧
      ∃ D : Loops.Descent P.f ((m.b s).map (Cell.singleB _ ℚ 1 V)),
        ∀ i l, loopValue (L.based i) (D.d l) = if l = i then 1 else 0 := by
  obtain ⟨hv, sep, path, reg, top, -⟩ := projective_curve_data V hd (H.seat (H.loc s))
  let : IsProper V.π := IsProjective.isProper _
  let := V.π.compactSpace_an (H.seat (H.loc s))
  obtain ⟨P⟩ := h.pinch n.regX reg
  obtain ⟨fin, bound⟩ := n.marked_bound C p meets tree fibres line proj hc
  let base := PathConnectedSpace.somePath x
  let L := A.affineLoops hx hw t legs base
  have read (i l : B) : (1 : Matrix B B ℤ) i l =
      loopValue ((L.arc i).map continuous_subtype_val) (A.α l) := by
    rw [A.read, loopValue_congr (p := (L.arc i).map continuous_subtype_val) (q := A.q i)
      (fun _ => rfl)]
  have rel : L.Relation := L.relation_of_full_rims hJ dim D rim ho cover apart label j₀ seam
  obtain ⟨m, hm⟩ := L.marking hv h P n bound top (ContinuousMap.subtypeVal W) hin A.α read rel
  exact ⟨P, base, m, rel, hm⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
