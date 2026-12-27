import SectionConjecture.LogBound.PlaneAnchor.SweptMark

/-!
# The shift of a single-cell marking from singular cohomology

Both geometric bases live on the initial fibre. Rewriting the point of
the second basis uses only equality of the locations. The path operation
on the dual loops is the separate calculation in `swept_turn_repr`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies

variable {H : Hall} {X : SchFT H.A} {n : Type} {x y : H.Pt}

/-- The final marked basis on the initial geometric fibre. -/
def singleBasisAt (e : x = y)
    (a : Basis n ℚ ((Cell.single X).HB (H.seat y) ℚ 1)) :
    Basis n ℚ (cohom ℚ (X.pt (H.seat x)) 1) := by
  subst y
  exact a.map (Cell.singleB _ ℚ 1 X)

/-- Each column is pulled back by the location equality alone. -/
theorem singleBasisAt_apply (e : x = y)
    (a : Basis n ℚ ((Cell.single X).HB (H.seat y) ℚ 1)) (j : n) :
    singleBasisAt (H := H) (X := X) e a j =
      Cell.singleB _ ℚ 1 X (Marking.remark e.symm (a j)) := by
  subst y
  rfl

/-- Its coordinates are exactly the left hand side of `swept_turn_repr`. -/
theorem singleBasisAt_repr (e : x = y)
    (a : Basis n ℚ ((Cell.single X).HB (H.seat y) ℚ 1))
    (w : (Cell.single X).HB (H.seat x) ℚ 1) (i : n) :
    (singleBasisAt (H := H) (X := X) e a).repr (Cell.singleB _ ℚ 1 X w) i =
      a.repr (Marking.remark e w) i := by
  subst y
  change a.repr ((Cell.singleB _ ℚ 1 X).symm (Cell.singleB _ ℚ 1 X w)) i = a.repr w i
  rw [LinearEquiv.symm_apply_apply]

/-- Transfer the columns of the shift across the single-cell comparison.
Only the two identifications of the geometric bases are required. -/
theorem shift_of_singleB [Fintype n] (e : x = y) (M : Matrix n n ℚ)
    (a : Basis n ℚ ((Cell.single X).HB (H.seat x) ℚ 1))
    (a' : Basis n ℚ ((Cell.single X).HB (H.seat y) ℚ 1))
    (b b' : Basis n ℚ (cohom ℚ (X.pt (H.seat x)) 1))
    (hb : ∀ i, b i = Cell.singleB _ ℚ 1 X (a i))
    (hb' : ∀ i, b' i = Cell.singleB _ ℚ 1 X (Marking.remark e.symm (a' i)))
    (shift : ∀ i, b i = ∑ j, M j i • b' j) :
    ∀ i, Marking.remark e (a i) = ∑ j, M j i • a' j := by
  subst y
  intro i
  apply (Cell.singleB (H.seat x) ℚ 1 X).injective
  rw [map_sum]
  simp only [map_smul]
  simpa only [hb, hb', Marking.remark] using shift i

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
