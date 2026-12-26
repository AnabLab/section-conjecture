import OAI.NumberTheory.Transcendence.AffineSol
import SectionConjecture.LogBound.LocalSplitting.ReceiverLift

/-!
# Pulling back the full translated cover to the two arguments

Trmark 119–141 and trperiod 982–1013. On a pair chart A, m is
pullback by addition on a principal origin chart D. Base change
preserves all components and the full fibre through the origin.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence MarkedCharts
open scoped TensorProduct

variable {k A D I : Type} [Field k] [CommRing A] [Algebra k A] [CommRing D]
  (m : D →+* A) (E : Type) [CommRing E] [Algebra D E]

/-- The whole translated cover after base change by m. -/
abbrev Cover :=
  letI := m.toAlgebra
  A ⊗[D] E

def fromCover : E →+* Cover m E :=
  letI := m.toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

variable (w : I → A)

/-- Use the two ordinary arguments as the polynomial coordinates. -/
abbrev coordinates : Algebra (MvPolynomial I k) (Cover m E) :=
  ((algebraMap A (Cover m E)).comp (MvPolynomial.aeval (R := k) w).toRingHom).toAlgebra

theorem cover_etale [Algebra.Etale D E] (he : (MvPolynomial.aeval (R := k) w).toRingHom.Etale) :
    letI := coordinates (k := k) m E w
    Algebra.Etale (MvPolynomial I k) (Cover m E) := by
  let := m.toAlgebra
  have h : (algebraMap A (Cover m E)).Etale := RingHom.etale_algebraMap.mpr inferInstance
  exact RingHom.Etale.stableUnderComposition _ _ he h

variable (p : A →ₐ[k] k) {E} {z : D →+* k}

/-- Every lift of the origin gives a unique lift through the pair origin. -/
def fibre (h : p.toRingHom.comp m = z) :
    Sol p.toRingHom (Cover m E) ≃ Sol z E := by
  letI := m.toAlgebra
  exact Sol.tensorEquiv.trans ⟨fun x => x.ofEq h, fun x => x.ofEq h.symm, fun _ => rfl,
    fun _ => rfl⟩

variable (χ : k →+* qbar) (a : Sol p.toRingHom (Cover m E))

def origin : Cover m E →+* qbar := χ.comp a.toRingHom

theorem origin_coord (i : I) :
    letI := coordinates (k := k) m E w
    origin m p χ a (coord k (Cover m E) i) = χ (p (w i)) := by
  let := coordinates (k := k) m E w
  change χ (a (algebraMap A _ (MvPolynomial.aeval w (MvPolynomial.X i)))) = _
  rw [Sol.commutes, MvPolynomial.aeval_X]
  rfl

/-- On the base of the marked chart this is precisely evaluation
through the original lift. -/
theorem origin_comp {U : Type} [CommRing U] (π : U →+* E)
    (h : p.toRingHom.comp m = z) (x : Sol z E) :
    (origin m p χ ((fibre m p h).symm x)).comp ((fromCover m E).comp π) =
      (χ.comp x.toRingHom).comp π := by
  let := m.toAlgebra
  refine RingHom.ext fun y => congrArg χ ?_
  exact DFunLike.congr_fun ((fibre m p h).apply_symm_apply x) (π y)

theorem sigma {S : Bottom} (W : Coords S) (π : S.A →+* E) (h : π (W.u 0) = 0) :
    ((fromCover m E).comp π) (W.u 0) = 0 := by
  rw [RingHom.comp_apply, h, map_zero]

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
