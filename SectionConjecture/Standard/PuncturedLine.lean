import SectionConjecture.Curves.LineInertia

/-!
# Geometric monodromy of finite covers of the punctured projective line
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Finite geometric monodromy of a punctured projective
line in characteristic zero has a generator bound depending only on the
punctures. In every finite Galois extension unramified off `S`, take the image
of the automorphisms fixing the algebraic constants. This is the geometric
monodromy group of a connected component after extension of constants.

SGA 1, Exp. XIII, Cor. 2.12, applied to the complement of the geometric
points above `S` in the projective line. One may use the number of these
geometric points as a bound, padding a generating tuple by identities.

Searched Mathlib, openai/math, TauCeti, pi1 and belyi. For the complex
punctured plane, openai/math proves freeness of the topological fundamental
group (`Curves.Bipartite.assemblyStepFreeLine`). The passage from finite
extensions over arbitrary constants to topological covers over the complex
numbers, and the comparison of their monodromy groups, still need work.
This result needs further decomposition. -/
theorem exists_generator_bound_punctured_line (K T M : Type) [Field K] [Field T]
    [Field M] [CharZero K] [Algebra K T] [Algebra T M] [Algebra K M]
    [IsScalarTower K T M] [IsAlgClosure T M] (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (S : Set (Place K T)) (hS : S.Finite) :
    ∃ n : ℕ, ∀ (E : IntermediateField T M) [FiniteDimensional T E] [IsGalois T E],
      inertiaSetOverPlaces M Sᶜ ⊆ E.fixingSubgroup → ∃ s : Fin n → Gal(E / T),
        Subgroup.closure (Set.range s) = (constantsFixing K T M).map
          (AlgEquiv.restrictNormalHom E) := by
  sorry

end SectionConjecture.Standard
