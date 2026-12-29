import Mathlib.RingTheory.RingHom.Etale

/-! Transport an étale ordering of the punctures along a change of base
while keeping a common specialization of the two rings. -/

set_option autoImplicit false

open scoped TensorProduct
open Algebra.TensorProduct

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

/-- Base change of an étale algebra, with a prescribed point on the
resulting square. -/
theorem etale_at_square {A B T Z : Type} [CommRing A] [CommRing B] [CommRing T] [CommRing Z]
    (p : A →+* T) (hp : p.Etale) (j : A →+* B) (y : T →+* Z) (x : B →+* Z)
    (comm : y.comp p = x.comp j) :
    ∃ (U : Type) (_ : CommRing U) (q : B →+* U) (f : T →+* U) (v : U →+* Z),
      q.Etale ∧ f.comp p = q.comp j ∧ v.comp q = x ∧ v.comp f = y := by
  let _ := p.toAlgebra
  let _ := j.toAlgebra
  let _ := (x.comp j).toAlgebra
  have : Algebra.Etale A T := hp.toAlgebra
  let x' : B →ₐ[A] Z := ⟨x, fun _ => rfl⟩
  let y' : T →ₐ[A] Z := ⟨y, fun a => RingHom.congr_fun comm a⟩
  let v := Algebra.TensorProduct.lift x' y' (fun _ _ => Commute.all _ _)
  refine ⟨B ⊗[A] T, inferInstance, algebraMap B _, includeRight.toRingHom, v.toRingHom,
    RingHom.etale_algebraMap.mpr inferInstance, ?_, ?_, ?_⟩
  · exact includeLeftRingHom_comp_algebraMap.symm
  · apply RingHom.ext
    intro b
    change v (b ⊗ₜ[A] (1 : T)) = x' b
    simp [v]
  · apply RingHom.ext
    intro t
    change v ((1 : B) ⊗ₜ[A] t) = y' t
    simp [v]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
