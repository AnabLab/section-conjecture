import SectionConjecture.Standard.DVRInertia

/-!
# Étaleness of the integral closure from trivial inertia
-/

namespace SectionConjecture.Standard.PuncturedLine

/-- If every valuation above a Dedekind domain with characteristic-zero residue fields has
trivial inertia, the integral closure in a finite Galois extension is étale. The condition on
the residue fields is not needed, see `SectionConjecture.Standard.etale_of_trivial_inertia`. -/
theorem etale_of_inertia_trivial (R T E : Type) [CommRing R] [IsDedekindDomain R]
    [Field T] [Field E] [CharZero T] [Algebra R T] [IsFractionRing R T] [Algebra T E]
    [Algebra R E] [IsScalarTower R T E] [FiniteDimensional T E] [IsGalois T E]
    (hchar : ∀ P : Ideal R, P.IsMaximal → CharZero (R ⧸ P))
    (hfix : ∀ V : ValuationSubring E, (∀ r : R, algebraMap R E r ∈ V) → V ≠ ⊤ →
      ∀ σ : Gal(E / T), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
        (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) :
    Algebra.Etale R (integralClosure R E) := by
  have _ := hchar
  exact etale_of_trivial_inertia R T E hfix

end SectionConjecture.Standard.PuncturedLine
