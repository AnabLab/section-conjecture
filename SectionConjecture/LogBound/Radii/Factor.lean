import SectionConjecture.LogBound.Radii.Product
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi

/-!
# The degree of a coordinate cover

Lemma C.1 (`lem:onedisk`) passes from an elementary abelian torsor
to the two-element quotients given by the coordinate characters.
This file concerns a single quotient.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
variable [IsDomain A] [IsPrincipalIdealRing A] [Nontrivial B]
variable [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Lemma C.1 (`lem:onedisk`), the quotient by one character kernel
is a finite étale double cover. After the given trivializing base
change the invariants are the functions on a two-element set.
The principal ideal assumption holds on the rescaled closed disk.
The splitting argument works even without invertibility of 2 or the
assumption that the original algebra is étale. -/
theorem factor_double (h₂ : IsUnit (2 : A)) (σ : Binary n →* (B ≃ₐ[A] B))
    (hσ : Torsor σ) (i : Fin n) : Double A (factor σ i) := by
  have hfin : Module.Finite A (factor σ i) :=
    Module.Finite.of_injective (factor σ i).val.toLinearMap Subtype.val_injective
  have hfree : Module.Free A (factor σ i) := by infer_instance
  obtain ⟨e, -⟩ := factor_split σ hσ i
  have : Algebra.Etale B (B ⊗[A] (factor σ i)) := Algebra.Etale.of_equiv e.symm
  refine ⟨hfin, hfree, Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat B, ?_⟩
  rw [← Module.finrank_baseChange (R := B), e.toLinearEquiv.finrank_eq,
    Module.finrank_pi, Fintype.card_multiplicative, ZMod.card]

end
end SectionConjecture.LogBound.Radii
