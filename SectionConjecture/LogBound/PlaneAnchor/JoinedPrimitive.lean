import SectionConjecture.LogBound.PlaneAnchor.GenericScalars
import SectionConjecture.LogBound.PlaneAnchor.NodalDescent
import SectionConjecture.LogBound.PlaneAnchor.PlaneTangent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Descent of a primitive on the component with its joining line

The affine function on the component is extended by a constant along the
line. All descent is through the original equation, including its line
factor. No smoothness of the plane model at a branch is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

variable {k B : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing B] [Algebra k B]

/-- Closed-point tests for the affine image of the curve and the line. -/
structure JoinedChart (f : MvPolynomial (Fin 2) k)
    (π : MvPolynomial (Fin 2) k →ₐ[k] B) : Prop where
  ne : f ≠ 0
  ordinary : ∀ z : Fin 2 → k, eval z f = 0 →
    eval z (pderiv 0 f) = 0 → eval z (pderiv 1 f) = 0 →
    let d := fun i j => eval z (pderiv i (pderiv j f))
    d 1 1 ≠ 0 ∧ d 1 1 * d 0 0 - (d 1 0) ^ 2 ≠ 0
  finite : π.Finite
  equation : π f = 0
  line : ∀ x : k, eval ![x, 0] f = 0
  hit : ∀ z : Fin 2 → k, eval z f = 0 → z 1 ≠ 0 →
    ∃ v : B →ₐ[k] k, ∀ i, v (π (X i)) = z i

/-- The full affine diagram, with the line in its given coordinate. -/
def joinLine (π : MvPolynomial (Fin 2) k →ₐ[k] B) :
    MvPolynomial (Fin 2) k →ₐ[k] B × Polynomial k :=
  π.prod (aeval ![Polynomial.X, 0])

variable {f : MvPolynomial (Fin 2) k} {π : MvPolynomial (Fin 2) k →ₐ[k] B}
  (h : JoinedChart f π) [IsReduced B] (u : B) (c : k)
  (same : ∀ v w : B →ₐ[k] k, (∀ i, v (π (X i)) = w (π (X i))) → v u = w u)
  (meet : ∀ v : B →ₐ[k] k, v (π (X 1)) = 0 → v u = c)

include h same meet in
/-- Present the plane image, including the dimension and fibre tests needed
for descent. A repeated irreducible factor would give a singular point at
which the Hessian has rank at most one. Apply the Nullstellensatz and
`hit` to compute the kernel. Use `ne` and the dimension of the polynomial
ring for the prime test. The product is finite over the image since both
factors are finite over the polynomial ring. Separate its points by the
two complementary idempotents and apply `same` and `meet`. -/
theorem JoinedChart.presentation :
    let j := joinLine π
    RingHom.ker j.rangeRestrict.toRingHom = Ideal.span {f} ∧
    Algebra.FiniteType k j.range ∧ Module.Finite j.range (B × Polynomial k) ∧
    (∀ p : Ideal j.range, p.IsPrime → p.IsMaximal ∨ p ∈ minimalPrimes j.range) ∧
    ∀ v w : B × Polynomial k →ₐ[k] k,
      (∀ a : j.range, v (algebraMap j.range (B × Polynomial k) a) =
        w (algebraMap j.range (B × Polynomial k) a)) →
      v (u, Polynomial.C c) = w (u, Polynomial.C c) := by
  sorry

include h same meet in
/-- The primitive descends through the actual plane equation. -/
theorem JoinedChart.primitive :
    RingHom.ker (joinLine π).rangeRestrict.toRingHom = Ideal.span {f} ∧
    ∃ R, π R = u ∧ (joinLine π R).2 = Polynomial.C c := by
  let j := joinLine π
  obtain ⟨ker, ft, fin, dim, compat⟩ := h.presentation u c same meet
  have inj : Function.Injective (algebraMap j.range (B × Polynomial k)) :=
    Subtype.val_injective
  have : IsReduced j.range := isReduced_of_injective j.range.val Subtype.val_injective
  have tang := plane_tangent f j.rangeRestrict j.rangeRestrict_surjective ker h.ordinary
  obtain ⟨a, ha⟩ := nodal_descent inj dim tang (generic_scalars inj)
    (u, Polynomial.C c) compat
  obtain ⟨R, hR⟩ := j.rangeRestrict_surjective a
  rw [← hR] at ha
  exact ⟨ker, R, congrArg Prod.fst ha.symm, congrArg Prod.snd ha.symm⟩

include h in
/-- Contract a differential equality with the tangent derivation. Work at
each minimal prime of the reduced image of the joined chart. On the fraction
field of that component the tangent derivation is defined by f_y and -f_x.
It extends to a finite field above it by separability. Apply the given
differential equality there. On the joining line use the constant primitive
and P(x,0) = 0. Intersect the primes and use the given kernel equality. -/
theorem JoinedChart.contract (ker : RingHom.ker (joinLine π).rangeRestrict.toRingHom =
    Ideal.span {f}) (P Q R : MvPolynomial (Fin 2) k)
    (line : ∀ x : k, eval ![x, 0] P = 0)
    (const : ∃ b : k, (joinLine π R).2 = Polynomial.C b)
    (diff : KaehlerDifferential.D k B (π R) =
      π P • KaehlerDifferential.D k B (π (X 0)) +
      π Q • KaehlerDifferential.D k B (π (X 1))) :
    f ∣ (pderiv 0 R * pderiv 1 f - pderiv 1 R * pderiv 0 f) -
      (P * pderiv 1 f - Q * pderiv 0 f) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
