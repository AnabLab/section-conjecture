import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking

/-!
# The marking on prescribed component and return paths

C2.5 and C2.16, trperiod, Lemma `lem:gen`. Keep the arcs in the
normalized component and the two exterior legs of each return. The
pinch and the positive turn are taken on that same collection of loops.
Changing the base point of a return to its waist preserves its row.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H : Hall} {V : SchFT H.A} {s r : H.Mark}
    {X D G B O OJ : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace OJ]
    {x : V.pt (H.seat (H.loc s))}
    {near : C(O, V.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {k : C(D, X)} {W : Set D} {t : I}
    {c : C(↥W, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    (L : Loops B near neck t c j join x)

/-- Both the sweep and the period marking use this descent. The integral
readings are on based loops, and the rational ones may be unbased. -/
structure CutBasis (f : C(V.pt (H.seat (H.loc s)), X)) (e : H.loc s = H.loc r) where
  m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1
  lattice : m.Lattice
  shift : ∀ i, Marking.remark e (m.b s i) =
    ∑ l, (1 + logRows B (incidence join)) l i • m.b r l
  descent : Descent f ((m.b s).map (Cell.singleB _ ℚ 1 V))
  integral : ∀ i l, loopValue (L.based i) (descent.d l) = if l = i then 1 else 0
  waist : ∀ i l, loopValue (L.waist (some i)) (Cell.singleB _ ℚ 1 V (m.b s l)) =
    if l = .inl i then 1 else 0
  component : ∀ i l, loopValue (L.component i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
    if l = .inr (.inl i) then 1 else 0
  graph : ∀ i l, loopValue (L.graph i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
    if l = .inr (.inr i) then 1 else 0

/-- Choose a flat lattice marking dual to the prescribed loops, reading
the unbased waist, component and graph representatives separately. -/
theorem cut_marking [BettiMarkingLaws] [TracePurity] [Cell.HBFinite]
    [FiniteDimensional ℚ (cohom ℚ X 1)] [Smooth V.π] [IsProjective V.π]
    [GeometricallyConnected V.π] (hd : ∀ y, V.π.rdim y = 1)
    (inputs : CollarInputs old near cone neck node t) (P : Pinch old near cone neck node t)
    (norm : Normalization node k)
    (bound : finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B)
    (outside : ∀ u : W, old (c u) = k u.val)
    {S : Set D} (A : ComponentBasis B S) (arc : ∀ i v, (L.arc i v).val = A.q i v)
    (rel : L.Relation) (a : Path s r) (e : H.loc s = H.loc r)
    (T : Turn V.π.pt (fun u => H.seat (H.loc (a u))) (fun y => y.val) near neck) :
    Nonempty (L.CutBasis (V := V) (s := s) (r := r) P.f e) := by
  obtain ⟨hv, sep, path, -, top, -⟩ := projective_curve_data V hd (H.seat (H.loc s))
  have read (i l : B) : (1 : Matrix B B ℤ) i l =
      loopValue ((L.arc i).map (ContinuousMap.subtypeVal W).continuous) (A.α l) := by
    rw [A.read]
    exact DFunLike.congr_fun (loopValue_congr (A := ℤ)
      (p := (L.arc i).map (ContinuousMap.subtypeVal W).continuous)
      (q := A.q i) (arc i)).symm (A.α l)
  obtain ⟨m, lat, -, dual, R, integ⟩ := L.marking hv inputs P norm bound top
    (ContinuousMap.subtypeVal W) outside A.α read rel
  refine ⟨m, lat, L.shift m inputs.ha rel dual a e T, R, integ, ?_, ?_, ?_⟩
  · intro i l
    simpa only [based, Sum.elim_inl, loopValue_conj] using dual (.inl i) l
  · intro i l
    simpa only [based, Sum.elim_inr, Sum.elim_inl, loopValue_conj] using dual (.inr (.inl i)) l
  · intro i l
    simpa only [based, Sum.elim_inr, loopValue_conj] using dual (.inr (.inr i)) l

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
