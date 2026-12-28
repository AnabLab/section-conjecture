import SectionConjecture.LogBound.SeedBridge.MarkedLevel
import SectionConjecture.LogBound.CurveAnchor.ChartAnchors

/-!
# The abelian data of the prefix on the Kummer chart

For #2120 and #3672 (piece IV of the prefix input). Trperiod 1092–1157, trmark 95–119.
Fix the actual scalar open `U` and the generic field `K`, embedded in `ℂ` compatibly with
`k`. Over one charted base, with the Kummer opens taken before the plane fibre, we
construct every input of `marked_sector_tests` that does not involve the spread:

* the number field of constants, containing `Complex.I` and a prescribed lower bound;
* the chart `S`, with the torus coordinates `y` as étale coordinates over the constants and
  over `ℚ`, every `y j - 1` a unit, and a prescribed finite family of functions of `U`
  inverted (for the later spread);
* the descended abelian variety, its universal vector extension and the section `Z` over the
  chart, a Betti basis, a continuous logarithm `L` and the adapted panel `Standard`;
* the generic desk with its bijective pass, the comparison with the generic point of `U`, and
  the flag data `t` over the generic desk with its jet comparison to `U.flagData`;
* continuous logarithms of the coordinates and the Kummer anchors at the identity pass.

The chart is read in `K` by an injective map that sends the coordinates to `U.coords K`;
the generic desk reads the chart through the same map. The data are bundled in the
structure `AbelianPrefix`; they pull back along every étale map of charts over the same
constants, also when the generic field grows (`AbelianPrefix.pull`, for the branch covers of
the plane pieces and the final common shrink), and the anchors are taken last
(`AbelianPrefix.anchors`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree
open Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

variable [Tangent.Current]
variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

local notation "h₀" => n + AGp.dim (model Gav)

/-- **The abelian data of the prefix on one chart** (piece IV of the prefix input). The torus
coordinates `y` of `S`, read in `K` by the injective `ι` as `U.coords K`, are étale coordinates
over the constants and over `ℚ`, and every `y j - 1` is a unit. Over `S.H` there are the
descended abelian variety `G`, its universal extension `Ev` with the section `Z`, a Betti
basis `a`, a logarithm `L` of `Z` and the adapted panel `A`; the generic desk `D₀` reads `S`
through `ι`, `Z` is the generic point of `U` at its mark, and `t` is the flag data on it with
the jet comparison `orig` to the flag data of `U` in the descended Lie basis. These are the
inputs of `marked_sector_tests` on lines 46–64 at `H := S.H`, with `α := RingEquiv.refl _` and
`φ := aeval y`. Trperiod 1092–1157, trmark 95–119. -/
structure AbelianPrefix (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] (S : Jacobi.AffineChart E₀) where
  /-- The torus coordinates on the chart. -/
  y : Fin h₀ → S.Aˣ
  /-- The chart read in the generic field. -/
  ι : S.A →+* K
  /-- The reading is injective. -/
  inj : Function.Injective ι
  /-- The coordinates are read as the torus coordinates of `U`. -/
  coord : ∀ j, ι (y j) = U.coords K j
  /-- Every `y j - 1` is a unit on the chart. -/
  sub_one : ∀ j, IsUnit ((y j : S.A) - 1)
  /-- The coordinates are étale over the constants. -/
  charted : Jacobi.Charted E₀ (fun j => (y j : S.A))
  /-- The coordinates are étale over `ℚ`. -/
  charted_rat : Jacobi.Charted ℚ (fun j => (y j : S.A))
  /-- The descended abelian variety. -/
  G : AGp (Sp S.H.E)
  /-- It is an abelian variety. -/
  abVar : G.AbVar
  /-- Its universal vector extension. -/
  Ev : G.VecExt
  /-- The extension is universal. -/
  universal : Ev.Universal
  /-- The section over the chart. -/
  Z : Ev.total.pt (Sp.pt (algebraMap S.H.E S.H.A))
  /-- A continuous logarithm of the section. -/
  L : C(S.H.Mark, Ev.total.Lie (base S.H))
  /-- The Betti basis. -/
  a : Basis (Fin h₀) ℚ ((single G.alg).HB (base S.H) ℚ 1)
  /-- The adapted abelian panel. -/
  A : Standard Ev Z a L
  /-- `L` is a logarithm of the section at every marking. -/
  hL : ∀ v, Ev.total.exp (base S.H) (L v) = atMark Ev.total Z v
  /-- The descent of the constants. -/
  ι₀ : Sp k ⟶ Sp S.H.E
  /-- The universal extension of `U` as the base change of `Ev`. -/
  cart : Cart ι₀ V.E.total Ev.total
  /-- The descent of the constants respects the complex points. -/
  e : ι₀.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap S.H.E ℂ)
  /-- The field of the generic desk. -/
  F₀ : IntermediateField ℚ ℂ
  /-- The generic desk. -/
  D₀ : Desk F₀
  /-- Its pass to the chart. -/
  p₀ : Pass D₀ S.H
  /-- The pass is bijective. -/
  bij : Function.Bijective p₀.ψ
  /-- The field of the desk is the fraction field of its ring. -/
  frac : letI := D₀.val.toAlgebra; IsFractionRing D₀.A F₀
  /-- At the mark of the generic desk the section is the generic point of `U`. -/
  hgen : atMark Ev.total Z (p₀.lift D₀.zero) =
    cart.pt e (V.E.total.map (algebraMap K ℂ)
      (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K))
  /-- The flag data on the generic desk. -/
  t : FlagData F₀ h₀
  /-- The generic desk read in the generic field. -/
  σ : F₀ →+* K
  /-- The jet comparison with the flag data of `U` in the descended Lie basis. -/
  orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis A.b))
  /-- The reading of the desk is compatible with the embeddings into `ℂ`. -/
  hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val
  /-- The generic desk reads the chart through `ι`. -/
  read : ∀ r, σ (D₀.val (p₀.ψ r)) = ι r
  /-- The coordinates of the flag data are those of the chart. -/
  ht : ∀ j, t.y j = D₀.val (p₀.ψ (y j))

/-- **The first chart of the prefix.** For every number field `F₁`, every finite family `bs`
of nonzero functions of `U` and every finite family `cs` of regular functions on `U`, there are
a number field `E₀ ⊇ F₁` containing `Complex.I`, an affine chart `S` over it and the abelian
data of the prefix on `S`, with every function of `bs` a unit on `S` and every function of `cs`
a function on `S`. The families are fixed on `U` before the chart is chosen, so `E₀` contains
the constants they need (`joint_desk`). Trperiod 1092–1157, trmark 95–119. -/
theorem exists_abelianPrefix [IsAlgClosed k] (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (F₁ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁]
    (bs : Finset (MvPolynomial (Fin n) U.C.R)) (hbs : ∀ b ∈ bs, b ≠ 0)
    (cs : Finset (Localization.Away U.h)) (hp : 0 < h₀) :
    ∃ (E₀ : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E₀) (S : Jacobi.AffineChart E₀)
      (P : AbelianPrefix U hh hinj S),
      F₁ ≤ E₀ ∧ Complex.I ∈ E₀ ∧ (∀ b ∈ bs, ∃ v : S.Aˣ, P.ι v = algebraMap _ K b) ∧
      ∀ c ∈ cs, ∃ v : S.A, P.ι v = U.toField hh hinj c := by
  sorry

variable {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}

/-- **Pulling the prefix back along an étale map of charts.** Let `c` be an étale map from a
chart `S'` over the same constants to `S`, and let `S'` be read injectively in a field `K'`
over `K` (with the same structure over the functions of `U` and over `ℂ`) compatibly with the
reading of `S` in `K`. Then the abelian data of the prefix pull back to `S'`, with the
coordinates `c.ψ ∘ y` and the reading `ι'`: the descended abelian variety, its universal
extension and the descent of the constants stay; the section, the generic desk and the flag
data are those of `S'` (trperiod 1092–1157, trmark 95–119, applied to `S'`). -/
theorem AbelianPrefix.pull (P : AbelianPrefix U hh hinj S) {S' : Jacobi.AffineChart E₀}
    (c : MarkedSystems.Hom S'.H S.H) (hc : c.ψ.Etale)
    {K' : Type} [Field K'] [CharZero K'] [Algebra k K'] [Algebra K' ℂ] [IsScalarTower k K' ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K'] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K']
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K'] [Algebra K K']
    [IsScalarTower (MvPolynomial (Fin n) U.C.R) K K'] [IsScalarTower K K' ℂ]
    (hinj' : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K'))
    (ι' : S'.A →+* K') (inj' : Function.Injective ι')
    (comm : ∀ r, ι' (c.ψ r) = algebraMap K K' (P.ι r)) :
    ∃ P' : AbelianPrefix (K := K') U hh hinj' S',
      (∀ j, (P'.y j : S'.A) = c.ψ (P.y j)) ∧ P'.ι = ι' := by
  sorry

/-- **Principal shrinking of the prefix.** The abelian data of the prefix restrict to every
principal open of the chart, with the same coordinates and the same reading in `K`. This is
the final common shrink of the later prefix pieces, taken before the Kummer anchors; it is
the case `K' := K` of `AbelianPrefix.pull`. -/
theorem AbelianPrefix.away (P : AbelianPrefix U hh hinj S) {f : S.A}
    (W : Jacobi.AffineChart.Away S f) :
    ∃ P' : AbelianPrefix U hh hinj W.U,
      (∀ j, (P'.y j : W.U.A) = W.loc.ψ (P.y j)) ∧ ∀ r, P'.ι (W.loc.ψ r) = P.ι r := by
  sorry

/-- **The Kummer anchors of the prefix**, at the identity pass of the chart (the inputs of
`marked_sector_tests` on lines 72–75 at `S := H`, `p := Pass.id H`). The chart is charted
by the coordinates, so no shrinking is needed (`KummerPanel.chart_anchors`). -/
theorem AbelianPrefix.anchors (P : AbelianPrefix U hh hinj S) (hi : Complex.I ∈ E₀) :
    ∃ (z : Fin h₀ → C(S.H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = S.H.eval s (P.y j)),
      ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull (Pass.id S.H)) := by
  have hy (j : Fin h₀) : P.y j ≠ 1 := by
    intro h
    have hu := P.sub_one j
    rw [h, Units.val_one, sub_self] at hu
    exact not_isUnit_zero hu
  exact chart_anchors (H := S.H) P.y hy hi P.charted

end SectionConjecture.LogBound.SeedBridge
