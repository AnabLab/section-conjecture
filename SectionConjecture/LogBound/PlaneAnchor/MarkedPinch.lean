import SectionConjecture.LogBound.PlaneAnchor.AdaptedBasis
import SectionConjecture.LogBound.PlaneAnchor.AdaptedTurn

/-!
# One integral marking for the pinch and the turn

C2 step 5. Apply the primitive loop criterion at the chosen mark. Extend
the resulting basis as a lattice marking. On this marking the component
and graph columns descend to the central fibre before reduction, and the
positive turn has the prescribed rational logarithm.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D]
    {H : Hall} {V : SchFT H.A} {G B O OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    {s r : H.Mark} {x : V.pt (H.seat (H.loc s))}
    {near : C(O, V.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    (L : Loops B near neck t c j join x)

/-- A turn formula in the marked single cell. The location equality
points in the direction of the turn, as in the period calculation. -/
theorem shift (m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1)
    (hi : Function.Injective near) (rel : L.Relation)
    (dual : ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
      if l = i then 1 else 0)
    (a : Path s r) (e : H.loc s = H.loc r)
    (T : Turn V.π.pt (fun u => H.seat (H.loc (a u))) (fun y => y.val) near neck) :
    ∀ i, Marking.remark e (m.b s i) =
      ∑ l, (1 + logRows B (incidence join)) l i • m.b r l := by
  exact shift_of_singleB (H := H) (X := V) e _ (m.b s) (m.b r)
    ((m.b s).map (Cell.singleB _ ℚ 1 V)) (singleBasisAt (H := H) (X := V) e (m.b r))
    (fun _ => rfl) (singleBasisAt_apply e (m.b r)) (L.turn m a e T hi rel dual)

variable {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {k : C(D, X)}

/-- Both the arithmetic transport and the pinch use the lattice of the
chosen loops. The descent includes the change-of-coefficients identity
for every homomorphism from the integers. -/
theorem marking [BettiMarkingLaws] [TracePurity] [Cell.HBFinite]
    [CompactSpace O] [DiscreteTopology (Option G)]
    [PathConnectedSpace (V.pt (H.seat (H.loc s)))] [T2Space (V.pt (H.seat (H.loc s)))]
    [FiniteDimensional ℚ (cohom ℚ X 1)]
    (hv : Compatible (Cell.single V))
    (h : CollarInputs old near cone neck node t) (P : Pinch old near cone neck node t)
    (n : Normalization node k)
    (hx : finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B)
    (hy : finrank ℚ (cohom ℚ (V.pt (H.seat (H.loc s))) 2) = 1)
    (ι : C(OC, D)) (hι : ∀ r, old (c r) = k (ι r))
    (α : B → cohom ℤ D 1)
    (hα : ∀ b l, (1 : Matrix B B ℤ) b l = loopValue ((L.arc b).map ι.continuous) (α l))
    (rel : L.Relation) :
    ∃ m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1,
      m.Lattice ∧
      (∀ A : ArithmeticSystem 2 H (G ⊕ B ⊕ G), m.DefinesArithmeticTransport A →
        A.Integral ∧ A.BettiIntegral) ∧
      (∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
        if l = i then 1 else 0) ∧
      ∃ R : Descent P.f ((m.b s).map (Cell.singleB _ ℚ 1 V)),
        ∀ i l, loopValue (L.based i) (R.d l) = if l = i then 1 else 0 := by
  obtain ⟨b, dual, span⟩ := L.primitive V _ h P n hx hy ι hι α hα rel
  obtain ⟨m, hm, lat, int⟩ := Integral.lattice_at_loops V hv s x L.based b dual span
  refine ⟨m, lat, int, ?_⟩
  rw [hm]
  exact ⟨dual, L.descend P rel _ dual span⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
