import SectionConjecture.LogBound.AbelianPanel.BoundaryRow

/-!
# The abelian row in the flag data of the scalar open (row 7g bookkeeping)

Trperiod 1092–1128. This specializes `Standard.matrix_eq` to the abelian
panel of the universal extension `V.E` of a scalar open `U` over `H.E`. If
`φ` sends the section `Z` to the generic point of `U`, the row is literally
the hypothesis `row` of `PeriodFlags.generated_with_coordinates`. There
`T = U.flagData … std.b` is built in the adapted Lie basis of the panel. The
torus coordinates of `T` are the scalar functions `U.z` read in `K`.

Not settled here: choosing `K`, `φ` and the units on the common base, and
`A = std.F.P` as the middle panel of the `SpanMaps`.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open Cell Module Matrix MvPolynomial SAV

namespace SectionConjecture.LogBound.AbelianPanel

open TorusCharts Vertical

variable {H : Hall} {Gav : SAV.AbVar H.E} {n : ℕ} {V : Universal Gav n}
  (U : ScalarOpen V.family)
  {Z : V.E.total.pt (Sp.pt (algebraMap H.E H.A))}
  {a : Basis (Fin (n + (model Gav).dim)) ℚ ((single (model Gav).alg).HB (base H) ℚ 1)}
  {L : C(H.Mark, V.E.total.Lie (base H))}
  {K : Type} [Field K] [CharZero K] [Algebra H.E K]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower H.E (MvPolynomial (Fin n) U.C.R) K]

/-- **The row hypothesis of `generated_with_coordinates`.** If `φ` sends the
section to the generic point of the scalar open, the abelian panel reads
off `boundaryConnection` of the `dlog` of the flag data, in the same Lie basis. -/
theorem Standard.matrix_flagData [CharZero H.E] [Algebra.IsAlgebraic ℚ H.E]
    (std : Standard V.E Z a L)
    (hL : ∀ v, V.E.total.exp (base H) (L v) = atMark V.E.total Z v)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    (φ : H.A →+* K) (hφ : (Sp.pt (algebraMap H.E H.A)).map φ = Sp.pt (algebraMap H.E K))
    (hgen : V.E.total.map φ hφ Z = U.generic K) (δ : Derivation ℚ K K) :
    std.F.P.matrix φ δ =
      PeriodFlags.boundaryConnection ((U.flagData hh hinj std.b).dlog δ) := by
  rw [std.matrix_eq hL φ hφ δ, hgen]
  rfl

/-- The torus coordinates of the flag data are the scalar functions of the
open, read in `K`. So the hypothesis `coords` of `generated_with_coordinates`
says that `φ` sends each unit to its scalar function. -/
theorem flagData_y [CharZero H.E] [Algebra.IsAlgebraic ℚ H.E] (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    (b : Basis (Fin (n + (model Gav).dim)) H.E V.E.total.ratLie)
    (j : Fin (n + (model Gav).dim)) :
    (U.flagData hh hinj b).y j = algebraMap (MvPolynomial (Fin n) U.C.R) K (U.z j) :=
  rfl

end SectionConjecture.LogBound.AbelianPanel
