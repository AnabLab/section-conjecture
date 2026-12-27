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

/-- Left multiplication by an upper triangular block matrix with unit corner
fixes a boundary row. -/
theorem fromBlocks_mul_boundaryRow [Fintype ι] {R : Type} [CommRing R] (B : Matrix Unit ι R)
    (Ω : Matrix ι ι R) (v : ι → R) :
    Matrix.fromBlocks 1 B 0 Ω * boundaryRow v = boundaryRow v := by
  ext (i | i) (j | j) <;>
    simp [boundaryRow, Matrix.mul_apply, Fintype.sum_sum_type]

/-- A plot of the Hall as an analytic disk over its field of definition. -/
def plotDisk (g : Plot H) : IteratedPeriods.AnalyticDisk H.E H.A where
  point z := { (H.loc (g.pt z)).toRingHom with commutes' := (H.loc (g.pt z)).commutes' }
  analytic := g.hol

/-- Contracting over `H.E` after restricting from `ℚ` is the contraction
over `ℚ` of the plot. -/
theorem plotDisk_map (g : Plot H) (x : Ω[H.A⁄ℚ]) :
    (plotDisk g).contractDifferential (KaehlerDifferential.map ℚ H.E H.A H.A x) = g.hit x := by
  have hx : x ∈ Submodule.span H.A (Set.range (KaehlerDifferential.D ℚ H.A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [KaehlerDifferential.map_D, IteratedPeriods.AnalyticDisk.contractDifferential_D]
    change (plotDisk g).velocity a = _
    exact ((plotDisk g).hasDerivAt_velocity a).unique (g.der a)
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add]
  | smul a y _ hy =>
    rw [map_smul, map_smulₛₗ, map_smulₛₗ, hy]
    rfl

/-- The extended coordinate forms of a rational Lie basis are the coordinate
forms of the extended basis. -/
theorem extendDual_coord_base {G' : AGp (Sp H.E)} (b : Basis ι H.E G'.ratLie) (i : ι) :
    extendDual (base H) (b.coord i) = (extendBasis (base H) b).coord i :=
  LinearMap.ext_on_range (G'.span_extend (base H)) (fun v => by
    rw [extendDual_extend]; exact (repr_extend b v i).symm)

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
  have := AGp.ExpTheory.assembled
  refine Panel.Fits.conn fun g i j => ?_
  set e := extendBasis (base H) std.b
  have hcoord (z : ℂ) (k : ι) :
      (std.F.P.P (g.pt z)).val (.inl ()) (.inr k) = e.repr (L (g.pt z)) k := by
    rw [std.row, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
  set D : ι → ℂ := fun k =>
    ((std.F.P.P (g.pt 0)).val * std.F.P.conn.map g.hit) (.inl ()) (.inr k)
  have hd (k : ι) : HasDerivAt (fun z => e.repr (L (g.pt z)) k) (D k) 0 := by
    simpa only [hcoord] using std.F.sound.conn g (.inl ()) (.inr k)
  have hl : HasDerivAt (fun z => L (g.pt z)) (∑ k, D k • e k) 0 := by
    have hsum : (fun z => L (g.pt z)) = fun z => ∑ k, e.repr (L (g.pt z)) k • e k :=
      funext fun z => (e.sum_repr _).symm
    rw [hsum]
    convert HasDerivAt.sum (u := Finset.univ) (fun k _ => (hd k).smul_const (e k)) using 1
    ext z
    simp [Finset.sum_apply]
  have hD (k : ι) : D k = g.hit (w k) := by
    have key := eval_invariant_exp_deriv (std.b.coord k) Z (fun t => H.eval (g.pt t))
      (fun t => map_eval (g.pt t)) (z := 0) (plotDisk g).contractDifferential
      (fun a => (plotDisk g).hasDerivAt_contractDifferential a) hl 0
      (Filter.Eventually.of_forall fun t => by rw [zero_add, hL]; rfl)
    rw [← hw, extendDual_coord_base, Basis.coord_apply, e.repr_sum_self] at key
    exact key.symm.trans (plotDisk_map g (w k))
  rw [boundaryRow_map w g.hit (map_zero _), std.row, fromBlocks_mul_boundaryRow]
  rcases i with i | i <;> rcases j with j | j
  · simpa [std.row, boundaryRow] using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  · simpa only [hcoord, boundaryRow, Matrix.of_apply, Function.comp_apply, ← hD] using hd j
  · simpa [std.row, boundaryRow] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · simpa [std.row, boundaryRow] using hasDerivAt_const (0 : ℂ) (std.Ω.val i j)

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
  choose w hw using fun k =>
    KaehlerDifferential.map_surjective ℚ H.E H.A (invariant (std.b.coord k) Z)
  let : Algebra H.A K := φ.toAlgebra
  have hc (r : H.E) : algebraMap H.E K r = φ (algebraMap H.E H.A r) := by
    have h1 := congrArg (fun s => s.toRingHom r) hφ
    simpa using h1.symm
  have : IsScalarTower H.E H.A K := IsScalarTower.of_algebraMap_eq hc
  rw [Panel.matrix, std.conn_eq hL w hw, boundaryRow_map _ _ (map_zero _),
    ← boundaryRow_eq_boundaryConnection]
  congr 1
  funext k
  rw [Function.comp_apply]
  have hinv : invariant (std.b.coord k) (E.total.map φ hφ Z) =
      KaehlerDifferential.map H.E H.E H.A K (invariant (std.b.coord k) Z) :=
    (map_invariant _ _).symm
  rw [hinv, ← hw k]
  generalize w k = x
  have hx : x ∈ Submodule.span H.A (Set.range (KaehlerDifferential.D ℚ H.A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [impulse_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
      Derivation.liftKaehlerDifferential_comp_D, PeriodFlags.overBase_apply]
    rfl
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul a y _ hy =>
    rw [map_smulₛₗ, map_smul, map_smul, hy, LinearMap.map_smul_of_tower]
    rfl

end SectionConjecture.LogBound.AbelianPanel
