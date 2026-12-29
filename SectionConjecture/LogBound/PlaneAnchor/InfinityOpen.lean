import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.PlaneChart
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The common open for the adjoint columns

Use the degree bounds in the resultant before changing coefficients.
The condition for the two affine patches to cover and for the roots
at infinity to be simple then has the same value along the full
central face, including at every choice of the free coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

/-- The two denominators of the adjoint calculation as one ring element. -/
def infinityTest (a : Terms d → R) : R :=
  let g := eval₂ Polynomial.C ![Polynomial.X, 0, 1] (form a)
  eval ![1, 0, 0] (form a) * Polynomial.resultant g (Polynomial.derivative g) d (d - 1)

/-- This identity requires no degree assumptions on the specialized form. -/
theorem map_infinityTest (f : R →+* S) (a : Terms d → R) :
    f (infinityTest a) = infinityTest (f ∘ a) := by
  have lead : f (eval ![1, 0, 0] (form a)) = eval ![1, 0, 0] (form (f ∘ a)) := by
    rw [eval₂_comp, eval₂_eq_eval_map, map_form]
    have same : f ∘ ![1, 0, 0] = ![(1 : S), 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [same]
  have line : Polynomial.map f (eval₂ Polynomial.C ![Polynomial.X, 0, 1] (form a)) =
      eval₂ Polynomial.C ![Polynomial.X, 0, 1] (form (f ∘ a)) := by
    rw [← map_form a f, eval₂_map]
    change Polynomial.mapRingHom f
      (eval₂ Polynomial.C ![Polynomial.X, 0, 1] (form a)) = _
    rw [eval₂_comp_left]
    congr 1
    · apply RingHom.ext
      intro r
      simp
    · funext i
      fin_cases i <;> simp
  dsimp only [infinityTest]
  rw [_root_.map_mul, lead, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, line]

/-- A single denominator in the time chart, before time is inverted. -/
def infinityFactor (a b : Terms d → R) : MvPolynomial (Option (Terms d)) R :=
  infinityTest fun i => C (a i) + X none * C (b i) + X none ^ 2 * X (some i)

/-- Only the central coefficients need to pass the test. -/
theorem face_infinityFactor (a b : Terms d → R) :
    aeval (R := R) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
      (X (σ := Terms d) (R := R)) 0) (infinityFactor a b) = C (infinityTest a) := by
  unfold infinityFactor
  rw [← AlgHom.coe_toRingHom, map_infinityTest, map_infinityTest C]
  congr 1
  funext i
  simp [OAI.AlgebraicGeometry.ZilberPink.Transport.splice]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
