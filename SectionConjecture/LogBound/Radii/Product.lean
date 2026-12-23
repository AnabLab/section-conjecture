import SectionConjecture.LogBound.Radii.Characters

/-!
# Reconstruction from the coordinate characters

Lemma C.1 (`lem:onedisk`), the product assertion. The subalgebras
are fixed in advance. This assertion can be proved independently of
choosing square-root generators in them.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
variable [IsDomain A] [IsPrincipalIdealRing A] [Nontrivial B]
variable [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Lemma C.1 (`lem:onedisk`), an elementary abelian torsor is the
fibre product of the pushouts by the coordinate characters.
After trivialization this is the product description of the group.
The case of zero characters is allowed. This lemma needs further decomposition. -/
theorem factor_product (h₂ : IsUnit (2 : A)) (σ : Binary n →* (B ≃ₐ[A] B))
    (hσ : Torsor σ) (hq : ∀ i, Double A (factor σ i)) : IsProduct (factor σ) := by
  sorry

end
end SectionConjecture.LogBound.Radii
