import SectionConjecture.LogBound.AbelianPanel.Standard
import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariantDeriv

/-!
# The boundary row of the actual abelian panel (row 7f of #2721)

Trperiod 1035–1058. In the adapted frame of `AbelianPanel.Standard` the
period matrix is `fromBlocks 1 (log coordinates) 0 Ω` with `Ω` constant.
So `dP = P ω` (`Panel.Fits`, unique by `Fits.conn`) forces the connection to
vanish outside the boundary row. That row holds the pullbacks along the
section `Z` of the invariant forms of the Lie basis `std.b`. The derivative
of the logarithm is the invariant form (`eval_invariant_exp_deriv`).

Read in a field `K` through `φ` and contracted with `δ`, the row is
`PeriodFlags.boundaryConnection` of the derivatives of the logarithm at the
image point, in the same basis `std.b`. This is the hypothesis `row` of
`PeriodFlags.generated_with_coordinates`. The sign is the raw
boundary-first one, before the path sign of `PeriodFlags.productMatrix`
(compare `pathRow` in `AbelianPanel/Shift.lean`).

Not settled here: taking `H.E` to be the field of the scalar open, `E` to be
its universal extension and `φ Z` to be its generic point. With those
choices `ScalarOpen.dlog_apply` turns the vector below into the `dlog` of
`ScalarOpen.flagData` in the basis `std.b`. That is the common base of
row 7g.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type}

/-- The matrix whose only nonzero entries are `w k`, in the boundary row
and column `k`. -/
def boundaryRow {M : Type} [Zero M] (w : ι → M) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) M :=
  Matrix.of fun i j => match i, j with
    | .inl _, .inr k => w k
    | _, _ => 0

/-- Entrywise maps preserving zero act on the boundary row. -/
theorem boundaryRow_map {M N : Type} [Zero M] [Zero N] (w : ι → M) (f : M → N)
    (hf : f 0 = 0) : (boundaryRow w).map f = boundaryRow (f ∘ w) := by
  ext (i | i) (j | j) <;> simp [boundaryRow, hf]

/-- Over `Fin h` and a field this is `PeriodFlags.boundaryConnection`. -/
theorem boundaryRow_eq_boundaryConnection {h : ℕ} {K : Type} [Field K] (v : Fin h → K) :
    boundaryRow v = PeriodFlags.boundaryConnection v := by
  ext (i | i) (j | j) <;> rfl

variable [Fintype ι] [DecidableEq ι] {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
  {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {L : C(H.Mark, E.total.Lie (base H))}

/-- **Row 7f, the connection.** In the adapted frame the connection of the
abelian panel is the boundary row of the pullbacks along `Z` of the
invariant forms of the Lie basis `std.b`. Here `w k` is any form over `ℚ`
that restricts to that invariant form over `H.E`. -/
theorem Standard.conn_eq (std : Standard E Z a L)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (w : ι → Ω[H.A⁄ℚ])
    (hw : ∀ k, KaehlerDifferential.map ℚ H.E H.A H.A (w k) = invariant (std.b.coord k) Z) :
    std.F.P.conn = boundaryRow w := by
  sorry

/-- **Row 7f, read at a point.** Read the Hall in `K` through `φ` and
contract with `δ`. The result is `boundaryConnection` of the derivatives
of the logarithm at the image point of `Z`, in the same Lie basis `std.b`. -/
theorem Standard.matrix_eq {h : ℕ} {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
    (std : Standard E Z a L)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    {K : Type} [Field K] [CharZero K] [Algebra H.E K] [CharZero H.E]
    [Algebra.IsAlgebraic ℚ H.E]
    (φ : H.A →+* K) (hφ : (Sp.pt (algebraMap H.E H.A)).map φ = Sp.pt (algebraMap H.E K))
    (δ : Derivation ℚ K K) :
    std.F.P.matrix φ δ = PeriodFlags.boundaryConnection (fun k =>
      (PeriodFlags.overBase H.E δ).liftKaehlerDifferential
        (invariant (std.b.coord k) (E.total.map φ hφ Z))) := by
  sorry

end SectionConjecture.LogBound.AbelianPanel
