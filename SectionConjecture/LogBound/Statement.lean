import SectionConjecture.AbelianVarieties.Logarithm

/-!
# The abelian logarithm bound (L)

The interface between Parts I and II of the frozen draft. The algebraically
closed base field `k` is an algebraic closure of ℚ. An algebra structure on
`PadicAlgCl p` specifies the embedding. A point in this field belongs to a
finite extension of ℚ_p, since the coordinate algebra on a chart has finite type.
We do **not** allow arbitrary points of the completion ℂ_p.
-/

open SAV
namespace SectionConjecture

open AV

/-- The condition (1.1) (`eq:ulcondition`) on the **algebraic** points of U. -/
def UniformCyclicDim {k : Type} [Field k] (G : AbVar k) (U : Set G.sch.left) (m : ℕ) : Prop :=
  ∀ b : G.Point k, image b ∈ U → (m : WithBot ℕ∞) ≤ cyclicDim b

/-- The local conclusion of (L) for one point of U, in arbitrary affine coordinates
at the point and at zero. The logarithm is specified by the limit in `HasLog`. -/
def LogBoundAt {k : Type} [Field k] {G : AbVar k}
    {L : Type} [Field L] [Algebra k L] [TopologicalSpace L] (y : G.Point L) (m : ℕ) : Prop :=
  ∀ (C : Chart G) (f : C.R →ₐ[k] L), C.point f = y →
    ∀ (O : OriginChart G) (z : O.R → L), O.HasLog y z →
      (m : Cardinal) ≤ Algebra.trdeg k (jointField f z)

/-- Theorem 1.2 (`thm:as6`, (L) labelled `AS`).
A uniform lower bound for the connected cyclic dimensions on the algebraic
points of a locally closed locus gives the joint transcendence degree bound
for every local point of the locus at every odd prime. -/
def LogBound : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (G : AbVar k) (U : Set G.sch.left) (m : ℕ), IsLocallyClosed U →
    UniformCyclicDim G U m →
    ∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ [Algebra k (PadicAlgCl p)] (y : G.Point (PadicAlgCl p)),
        image y ∈ U → LogBoundAt y m

/-- The lower bound zero needs no arithmetic inputs. -/
theorem logBoundAt_zero {k : Type} [Field k] {G : AbVar k}
    {L : Type} [Field L] [Algebra k L] [TopologicalSpace L] (y : G.Point L) :
    LogBoundAt y 0 := by
  intro C f hf O z hz
  simp

end SectionConjecture
