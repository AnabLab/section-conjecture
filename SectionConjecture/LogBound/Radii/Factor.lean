import SectionConjecture.LogBound.Radii.Characters

/-!
# The degree of a coordinate cover

Lemma C.1 (`lem:onedisk`) passes from an elementary abelian torsor
to the two-element quotients given by the coordinate characters.
This file concerns a single quotient.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
variable [IsDomain A] [IsPrincipalIdealRing A] [Nontrivial B]
variable [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Lemma C.1 (`lem:onedisk`), the quotient by one character kernel
is a finite étale double cover. After the given trivializing base
change the invariants are the functions on a two-element set.
The principal ideal assumption holds on the rescaled closed disk.
This lemma needs further decomposition. -/
theorem factor_double (h₂ : IsUnit (2 : A)) (σ : Binary n →* (B ≃ₐ[A] B))
    (hσ : Torsor σ) (i : Fin n) : Double A (factor σ i) := by
  sorry

end
end SectionConjecture.LogBound.Radii
