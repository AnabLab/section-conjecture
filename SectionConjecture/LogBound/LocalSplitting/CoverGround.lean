import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback

/-!
# The ground square on the paired cover

Trmark 124–149. Addition is a morphism over the same field as
the polynomial coordinates. Restriction from the translated cover
therefore gives the ground square before taking either lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open scoped TensorProduct

variable {k A D I : Type} [Field k] [CommRing A] [Algebra k A] [CommRing D] [Algebra k D]
  (m : D →ₐ[k] A) (E : Type) [CommRing E] [Algebra D E] (w : I → A)

/-- Ground compatibility of the map used with the pair patch. -/
theorem fromCover_ground (t : k) :
    letI := coordinates (k := k) m.toRingHom E w
    fromCover m.toRingHom E (algebraMap D E (algebraMap k D t)) =
      algebraMap (MvPolynomial I k) (Cover m.toRingHom E) (MvPolynomial.C t) := by
  let := m.toRingHom.toAlgebra
  change fromCover m.toRingHom E (algebraMap D E (algebraMap k D t)) =
    algebraMap A _ (MvPolynomial.aeval w (MvPolynomial.C t))
  rw [MvPolynomial.aeval_C, ← m.commutes]
  exact (Algebra.TensorProduct.algebraMap_apply' (A := A) (B := E) (algebraMap k D t)).symm

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
