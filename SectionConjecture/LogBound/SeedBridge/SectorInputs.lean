import SectionConjecture.LogBound.SeedBridge.MarkedDisplays

/-!
# The inputs of the marked sector displays

Trperiod 1092–1157 and trmark 95–119. One structure for all inputs of
`marked_sector_displays` that are chosen before any order: the abelian data at the generic
mark, the original desk with its flag, the chart, the panel `Y` of the plane degeneration with
the central panel `C₀`, the level-four cover and the anchor. The prefix pieces I–IV produce
one (`prefix_inputs`). A caller then applies `marked_sector_displays` to the fields (as in the
example at the end) and to its own list of orders `(a' j, R' j)`, so the desk, its generators
and its tests do not depend on that list.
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

/-- **The inputs of `marked_sector_displays`** for the scalar open `U` and the generic field
`K` (trperiod 1092–1157, trmark 95–119), with the names of that theorem. They come from the
prefix pieces (see `prefix_inputs`): the abelian data `A` on the chart `H` of piece IV with the
original desk `D₀` and its flag `t` (`AbelianPrefix`), the chart `S` with the étale pass `p`,
the panel `Y` of the plane degeneration of piece II with the central panel `C₀` and the
spanning maps of piece I (`reduced_span`), and the level-four cover `f` with the anchor of
piece III (`joint_level_anchor_of_smoothing`). -/
structure SectorInputs (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)) where
  /-- The chart of the abelian data. -/
  H : Hall
  G : AGp (Sp H.E)
  E : G.VecExt
  Z : E.total.pt (Sp.pt (algebraMap H.E H.A))
  L : C(H.Mark, E.total.Lie (AbelianPanel.base H))
  ι₀ : Sp k ⟶ Sp H.E
  F₀ : IntermediateField ℚ ℂ
  a : Basis (Fin (n + (model Gav).dim)) ℚ ((single G.alg).HB (AbelianPanel.base H) ℚ 1)
  A : Standard E Z a L
  hL : ∀ v, E.total.exp (AbelianPanel.base H) (L v) = atMark E.total Z v
  /-- The descended group is an abelian variety. -/
  abVar : G.AbVar
  /-- The extension is universal. -/
  universal : E.Universal
  /-- The original desk. -/
  D₀ : Desk F₀
  p₀ : Pass D₀ H
  bij : Function.Bijective p₀.ψ
  frac₀ : letI := D₀.val.toAlgebra; IsFractionRing D₀.A F₀
  cart : Cart ι₀ V.E.total E.total
  e : ι₀.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap H.E ℂ)
  hgen : atMark E.total Z (p₀.lift D₀.zero) =
    cart.pt e (V.E.total.map (algebraMap K ℂ)
      (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K))
  t : FlagData F₀ (n + (model Gav).dim)
  σ : F₀ →+* K
  orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis A.b))
  hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val
  /-- The étale coordinates of the chart. -/
  R₀ : Type
  [ring : CommRing R₀]
  α : H.A ≃+* R₀
  φ : MvPolynomial (Fin (n + AGp.dim (model Gav))) ℚ →+* R₀
  hφ : φ.Etale
  y : Fin (n + AGp.dim (model Gav)) → H.Aˣ
  hy : ∀ j, α (y j) = φ (X j)
  ht : ∀ j, t.y j = D₀.val (p₀.ψ (y j))
  /-- The chart of the panels, étale over `H`. -/
  S : Hall
  p : Pass S H
  hp : p.ψ.Etale
  /-- The panel of the plane degeneration, the central panel and the spanning maps. -/
  N : FI
  c : Type
  r : Type
  [decC : DecidableEq c]
  [finC : Fintype c]
  [decR : DecidableEq r]
  [finR : Fintype r]
  Y : Panel 2 S N
  C₀ : Panel 2 S c
  R : Panel 2 S r
  m : SpanMaps C₀ Y R (A.F.P.pull p)
  sound : Y.Sound
  growth : Coefficients.Moderate Y.P
  w : N → ℤ
  d : N → ℤ
  W : ∀ s j, (Y.fiber s).W j = std (-w) (-j)
  Fil : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d)
  /-- The logarithms of the coordinates and the Kummer anchors. -/
  z : Fin (n + AGp.dim (model Gav)) → C(H.Mark, ℂ)
  hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j)
  hi : Complex.I ∈ H.E
  ak : ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull p)
  /-- The level-four cover with the anchor of `Y`. -/
  J : Hall
  f : Pass J S
  he : f.ψ.Etale
  hf : f.ψ.Finite
  fourA : Period.LevelFour ((A.F.P.pull p).pull f).toArithmeticSystem
  fourY : Period.LevelFour (Y.pull f).toArithmeticSystem
  u : (Panel.tate 2 J 0).Map (Y.pull f)
  hu : u.Mono
  ay : CurveDetection.Anchor (Y.pull f)

attribute [instance] SectorInputs.ring SectorInputs.decC SectorInputs.finC SectorInputs.decR
  SectorInputs.finR

/-- The fields fit `marked_sector_displays` literally. -/
example {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    (X : SectorInputs U hh hinj) : True := by
  have := marked_sector_displays.{0, 0, 0} U X.A X.hL X.D₀ X.p₀ X.bij X.frac₀ X.cart X.e X.hgen hh
    hinj X.orig X.hσ X.α X.φ X.hφ X.y X.hy X.ht X.p X.hp X.Y X.C₀ X.R X.m X.sound X.growth X.w X.d
    X.W X.Fil X.hz X.hi X.ak X.f X.he X.hf X.fourA X.fourY X.u X.hu X.ay
  trivial

end SectionConjecture.LogBound.SeedBridge
