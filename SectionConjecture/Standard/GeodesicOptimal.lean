import SectionConjecture.AbelianVarieties.Subvariety.Component

/-!
# Geodesic-optimal subvarieties of a subvariety of an abelian variety

The geodesic closure of an irreducible closed subset `Z` of an abelian variety is the smallest
coset of an abelian subvariety which contains `Z`. The translating point need not be torsion. The
geodesic defect is `dim ⟨Z⟩_geo - dim Z`, and `Z ⊆ X` is geodesic-optimal in `X` if every larger
irreducible closed subset of `X` has a larger defect (P. Habegger, J. Pila, *O-minimality and
certain atypical intersections*, Ann. Sci. Éc. Norm. Supér. 49 (2016), §§2, 6). The directions of
the geodesic closures of the geodesic-optimal subvarieties of `X` form a finite set.
-/

open CategoryTheory SAV

namespace SectionConjecture.Standard

open AV

variable {k : Type} [Field k] {G : AbVar k}

/-- The coset `z + H` of the abelian subvariety `H` is the geodesic closure of `Z`: the smallest
coset of an abelian subvariety which contains `Z`. The point `z` is taken in `Z`, so that every
coset which contains `Z` has the form `z + H'`. -/
structure IsGeodesicClosure (Z : Set G.sch.left) (z : G.Point k) (H : Subvariety G) : Prop where
  /-- The translating point is a point of `Z`. -/
  mem : image z ∈ Z
  /-- The set `Z` lies in `z + H`. -/
  subset : Z ⊆ (shift z).left ⁻¹' H.carrier
  /-- The coset `z + H` is the smallest one. -/
  le : ∀ H' : Subvariety G, Z ⊆ (shift z).left ⁻¹' H'.carrier → H.carrier ⊆ H'.carrier

/-- The closed irreducible subset `Z` of `X` is geodesic-optimal in `X`: every larger closed
irreducible subset `Z'` of `X` has a larger geodesic defect,
`dim ⟨Z⟩_geo - dim Z < dim ⟨Z'⟩_geo - dim Z'`. All these dimensions are natural numbers, and the
inequality is written without subtraction. -/
structure IsGeodesicOptimal (X Z : Set G.sch.left) : Prop where
  /-- The subset is closed. -/
  closed : IsClosed Z
  /-- The subset is irreducible. -/
  irreducible : IsIrreducible Z
  /-- The subset lies in `X`. -/
  subset : Z ⊆ X
  /-- The defect grows strictly. -/
  lt : ∀ Z' : Set G.sch.left, IsClosed Z' → IsIrreducible Z' → Z ⊆ Z' → Z' ⊆ X → Z ≠ Z' →
    ∀ (z z' : G.Point k) (H H' : Subvariety G),
      IsGeodesicClosure Z z H → IsGeodesicClosure Z' z' H' →
        H.dim + topologicalKrullDim Z' < H'.dim + topologicalKrullDim Z

/-- **Standard result.** The geodesic closures of the geodesic-optimal subvarieties of a fixed
subvariety `X` of an abelian variety are translates of finitely many abelian subvarieties:
P. Habegger and J. Pila, *O-minimality and certain atypical intersections*, Ann. Sci. Éc. Norm.
Supér. (4) 49 (2016), 813–858, Proposition 6.1.

They work over `ℂ`. The statement here is over an algebraic closure `k` of `ℚ` and follows by
base change along an embedding `k → ℂ`. Abelian subvarieties of `G_ℂ` are defined over `k`. If `Z`
is geodesic-optimal in `X` over `k` and `Z_ℂ ⊆ W ⊆ X_ℂ` with a defect of `W` at most that of `Z`,
then `W` lies in a component of `X_ℂ ∩ (z + H)`, where `z ∈ Z(k)` and `H` is the direction of `W`.
This component is defined over `k` and its defect is at most that of `W`, so it equals `Z_ℂ`. Thus
`Z_ℂ` is geodesic-optimal in `X_ℂ`, and its geodesic closure is that of `Z`.

The proof in the source uses the theorem of Ax on the exponential map of an abelian variety and
the definability of dimensions. No form of it was found in Mathlib, openai/math or the other
dependencies (searched for Ax, Habegger, geodesic, weakly special and optimal; the development
`OAI/AlgebraicGeometry/ZilberPink` treats special subvarieties of mixed Shimura varieties, where
the translates are torsion). This needs further decomposition. -/
theorem finite_geodesicOptimal_directions [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (X : Set G.sch.left) (hX : IsClosed X) (hXi : IsIrreducible X) :
    {C : Set G.sch.left | ∃ (Z : Set G.sch.left) (z : G.Point k) (H : Subvariety G),
      IsGeodesicOptimal X Z ∧ IsGeodesicClosure Z z H ∧ H.carrier = C}.Finite := by
  sorry

end SectionConjecture.Standard
