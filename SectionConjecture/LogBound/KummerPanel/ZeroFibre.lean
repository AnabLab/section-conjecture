import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Root
import Mathlib.RingTheory.Etale.Basic

/-!
# The finite étale fibre of a normalized root chart at zero

Trmark 190–211. Keep the whole fibre algebra over the base ring.
This allows comparison after adjoining a variable root to the base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] (D : Tab A)
  (f : B →+* D.L) (F : Type) [CommRing F] [Algebra B F]

def zeroSection : D.R →+* A := D.ptHom (.id A) 0 (D.clear_zero _)

/-- Take the fibre at the section of the normalized cover. -/
def Fibre : Type :=
  letI := (zeroSection D).toAlgebra
  A ⊗[D.R] D.Cap f F

namespace Fibre

instance : CommRing (Fibre D f F) :=
  inferInstanceAs (letI := (zeroSection D).toAlgebra; CommRing (A ⊗[D.R] D.Cap f F))

instance : Algebra A (Fibre D f F) :=
  inferInstanceAs (letI := (zeroSection D).toAlgebra; Algebra A (A ⊗[D.R] D.Cap f F))

theorem etale (hh : D.Healed f F) : Algebra.Etale A (Fibre D f F) := by
  have : Algebra.Etale D.R (D.Cap f F) := hh.etale
  let := (zeroSection D).toAlgebra
  exact inferInstanceAs (Algebra.Etale A (A ⊗[D.R] D.Cap f F))

theorem finite (hh : D.Healed f F) : Module.Finite A (Fibre D f F) := by
  have : Module.Finite D.R (D.Cap f F) := hh.finite
  let := (zeroSection D).toAlgebra
  exact inferInstanceAs (Module.Finite A (A ⊗[D.R] D.Cap f F))

/-- Restrict a regular function of the normalization to zero. -/
def inc : D.Cap f F →+* Fibre D f F :=
  letI := (zeroSection D).toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

theorem inc_base (a : D.R) :
    inc D f F (algebraMap D.R _ a) = algebraMap A _ (zeroSection D a) := by
  let := (zeroSection D).toAlgebra
  exact (Algebra.TensorProduct.includeRight.commutes a).trans
    (IsScalarTower.algebraMap_apply D.R A (A ⊗[D.R] D.Cap f F) _)

variable {S : Type} [CommRing S] [Algebra A S]

/-- A point of the normalization above the section gives an algebra
map of the fibre. -/
theorem lift (l : D.Cap f F →+* S) (h : ∀ a, l (algebraMap D.R _ a) =
    algebraMap A S (zeroSection D a)) :
    ∃ v : Fibre D f F →ₐ[A] S, ∀ a, v (inc D f F a) = l a := by
  let := (zeroSection D).toAlgebra
  let : Algebra D.R S := Algebra.compHom _ (zeroSection D)
  have : IsScalarTower D.R A S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : D.Cap f F →ₐ[D.R] S := ⟨l, h⟩
  let v := Algebra.TensorProduct.lift (Algebra.ofId A S) u (fun _ _ => Commute.all ..)
  exact ⟨v, fun a => (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
    ((congrArg (· * u a) (map_one (Algebra.ofId A S))).trans (one_mul _))⟩

end Fibre

end SectionConjecture.LogBound.KummerPanel
