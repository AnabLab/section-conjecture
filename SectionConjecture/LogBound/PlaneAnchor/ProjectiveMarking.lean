import SectionConjecture.LogBound.PlaneAnchor.CurveMarkData
import SectionConjecture.LogBound.PlaneAnchor.MarkedPinch
import SectionConjecture.LogBound.PlaneAnchor.MarkedRank
import SectionConjecture.LogBound.PlaneAnchor.NormalizedLoops
import SectionConjecture.LogBound.PlaneAnchor.PuncturedExterior

/-!
# Mark a smooth projective curve from a two-component normalization

Use the normalization of the central curve to bound its first Betti
number. The two marked exteriors supply the component paths and the
tree relation. No rank or marking on the smooth fibre is an input.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module Necks
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {X O G B : Type} [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option G)] [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    {H : Hall} {V : SchFT H.A} {s : H.Mark}
    {near : C(O, V.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)} {t : I}
    {join : G → Prop} [DecidablePred join]

/-- Construct the pinch, the adapted loops and their lattice marking
simultaneously. The integral basis on the original component can be
chosen by component_source, before either exterior is cut out. -/
theorem projective_marking [BettiMarkingLaws] [TracePurity] [Purity] [Cell.HBFinite]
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
    (hw : ∀ i u, A.q i u ∈ W) [PathConnectedSpace W]
    {J : Type} [TopologicalSpace J] [Plots J] [CompactSpace J] [PathConnectedSpace J]
    {S U : Set J} [Fintype S] (hJ : BettiRegular J) (dim : PureDim J 1)
    (D : ∀ i : S, Tree.Disk i) (rim : ∀ i, Tree.Rim (D i) U)
    (ho : IsClosed U) (avoid : U ⊆ Sᶜ)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ U ∨ ∃ i, x ∈ (rim i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (rim i).patch (rim j).patch)
    (label : Option {i // join i} ≃ S)
    {c : C(↥W, O)} {j : C(↥U, O)} (attach : Attachments near neck c j join)
    (hin : ∀ u : W, old (c u) = k u.val)
    (d : Option G → Circle) (z : Option G → C(I, Circle))
    (seam : ∀ a r, near (j ((rim (label a)).boundary r)) =
      neck (a.map Subtype.val, 0, positiveTurn (d (a.map Subtype.val)) r))
    (x : V.pt (H.seat (H.loc s))) :
    ∃ (P : Pinch old near cone neck node t) (L : Loops B near neck t c j join x)
      (m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1),
      L.d = d ∧ L.z = z ∧ (∀ i r, (L.arc i r).val = A.q i r) ∧ L.Relation ∧
      m.Lattice ∧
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
  let := Tree.exterior_pathConnected dim D rim ho avoid cover apart
  obtain ⟨L, he, hz, ha, read⟩ := A.realize attach hx hw t x d z
  have rel : L.Relation := L.relation_of_rims hJ dim D rim ho cover apart label
    (by rw [he]; exact seam)
  obtain ⟨m, hm⟩ := L.marking hv h P n bound top (ContinuousMap.subtypeVal W) hin A.α read rel
  exact ⟨P, L, m, he, hz, ha, rel, hm⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
