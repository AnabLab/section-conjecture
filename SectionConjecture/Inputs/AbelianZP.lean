import SectionConjecture.AbelianVarieties.Cosets

/-!
# The abelian non-density theorem

The exact high-codimension case needed in Lemma 7.3 (`lem:zpopen`) is
stated in *The Abelian Zilber–Pink Conjecture*, 24 September 2026,
`build/sections/01-introduction.tex`, lines 59–71, Theorem
`thm:nondensity`. We do not require the stronger finiteness conclusion
of `thm:main`.
-/

open SAV

namespace SectionConjecture.Inputs

open AV

/-- The intersection X ∩ A^[dim X + 1] on algebraic points, in the
notation at lines 59–63. All translates of B by torsion points together
are its division hull, by surjectivity of multiplication on B over an
algebraically closed field. See `Subvariety.inDivisionHull_iff`.
We use addition to express the strict codimension inequality. -/
def highCodimension {k : Type} [Field k] (G : AbVar k) (X : Set G.sch.left) : Set G.sch.left :=
  {z | ∃ x : G.Point k, image x = z ∧ image x ∈ X ∧
    ∃ B : Subvariety G, B.dim + topologicalKrullDim X < G.dim ∧ B.inDivisionHull x}

/-- Theorem `thm:nondensity`, lines 67–71 of the introduction.
The exceptional set ranges over all abelian subvarieties. The hypothesis
on X is exclusion of every *individual* proper torsion coset. -/
def AbelianZP : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (G : AbVar k) (X : Set G.sch.left), IsClosed X → IsIrreducible X →
    NoProperTorsionCoset G X → ¬ X ⊆ closure (highCodimension G X)

end SectionConjecture.Inputs
