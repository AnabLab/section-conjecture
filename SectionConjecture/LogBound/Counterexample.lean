import SectionConjecture.LogBound.Statement

open SAV

namespace SectionConjecture

open AV

namespace LogBound

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}

/-- The local data of equation (10.1) (`eq:counter`), before any projection.
The uniform dimension condition holds on the original locally closed locus. -/
structure Counterexample (G : AbVar k) (U : Set G.sch.left)
    (m : ℕ) (y : G.Point (PadicAlgCl p)) where
  locallyClosed : IsLocallyClosed U
  uniform : UniformCyclicDim G U m
  odd : Odd p
  mem : image y ∈ U
  chart : Chart G
  f : chart.R →ₐ[k] PadicAlgCl p
  point : chart.point f = y
  origin : OriginChart G
  z : origin.R → PadicAlgCl p
  log : origin.HasLog y z
  small : Algebra.trdeg k (jointField f z) < (m : Cardinal)

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
theorem Counterexample.positive (x : Counterexample G U m y) : 0 < m := by
  by_contra! hm
  have h := x.small
  simp [Nat.eq_zero_of_le_zero hm] at h

end LogBound

end SectionConjecture
