import SectionConjecture.LogBound.MarkedCharts.ChartHall

/-!
# The hall of the ordered moving chart

The point comes from the chosen lift on the zero section. Every point
of this hall agrees with it on the descended constants.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial

namespace MovingChart

variable {k E T : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing E] [CommRing T] [IsDomain T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {A : RationalChart f}
  {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)
  (σ : k →+* ℂ) (z : E →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)

/-- The ordered chart over the embedded field of definition, anchored
by the point on the zero section. -/
def orderedHall : Hall :=
  D.hall σ (D.geo σ
    (letI : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
     isDomain_tensor_of_isAlgClosed (R := T)))
    (D.point z) (D.point_fieldMap hz)

/-- The anchor restricts along the given zero section. -/
theorem orderedHall_anchor : (D.orderedHall σ z hz).a.toRingHom = z.comp D.toSpread := rfl

/-- At every point the descended constants are read through the same embedding. -/
theorem orderedHall_fieldMap (s : (D.orderedHall σ z hz).Pt) (x : A.F) :
    s (D.fieldMap x) = σ x := by
  let e := IntermediateField.equivMap A.F σ.toRatAlgHom
  have h := s.commutes (e x)
  change s (D.fieldMap (e.symm (e x))) = σ x at h
  rwa [e.symm_apply_apply] at h

/-- The field of the hall contains every prescribed field whose chosen
lift is in the chart field and is read identically by the embedding. -/
theorem orderedHall_contains (F₀ : IntermediateField ℚ ℂ) (j : F₀ →+* k)
    (hj : ∀ x : F₀, σ (j x) = x) (hF : ∀ x : F₀, j x ∈ A.F) :
    F₀ ≤ (D.orderedHall σ z hz).E := by
  intro x hx
  exact ⟨j ⟨x, hx⟩, hF _, hj _⟩

end MovingChart
end SectionConjecture.LogBound.MarkedCharts
