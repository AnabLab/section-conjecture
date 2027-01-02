import SectionConjecture.LogBound.TorusCharts.CentredSpread

/-!
# The field extension of a centre is finite

Trmark 95–119. A spread model is monogenic: its ring is the root ring of a monic polynomial
whose degree is the degree of the field extension. The ring embeds into the field, so the
polynomial is not constant and the extension is finite.

Part of #2920 (`HReading.trace_at_packet`): `MarkedCentres.ordered_seed_trace` takes
`[FiniteDimensional K L]`, and the statements about packets carry a centre without this
instance.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

open Polynomial

namespace Spread.Model

variable {R : Type} [CommRing R] {h : R} {K L : Type} [Field K] [Field L] [Algebra R K]
  [Algebra K L]

/-- The polynomial of a spread model is not constant: its root ring embeds into a field, so
it is not the zero ring. -/
theorem natDegree_pos (M : Spread.Model h K L) : 0 < M.p.natDegree := by
  have := M.domain
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h1 : M.p = 1 := M.monic.natDegree_eq_zero.1 h0
  have h2 : (AdjoinRoot.mk M.p) M.p = (AdjoinRoot.mk M.p) 1 := congrArg _ h1
  rw [AdjoinRoot.mk_self, map_one] at h2
  exact zero_ne_one h2

/-- The field extension of a spread model is finite: its degree is the degree of the
polynomial of the model (`degree`), which is positive. -/
theorem finiteDimensional (M : Spread.Model h K L) : FiniteDimensional K L :=
  Module.finite_of_finrank_pos (M.degree ▸ M.natDegree_pos)

end Spread.Model

/-- The field extension of a centre is finite, as that of its spread model is. -/
theorem Centre.finiteDimensional {k : Type} [Field k] {G : SAV.AbVar k} {n N : ℕ}
    {V : Vertical.Universal G n} {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] (B : Centre U N K L) :
    FiniteDimensional K L :=
  B.M.finiteDimensional

end SectionConjecture.LogBound.TorusCharts
