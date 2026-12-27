import SectionConjecture.LogBound.LocalSplitting.DivisionLift
import SectionConjecture.LogBound.TraceCharts.BlockLevel

/-!
# Reading the marked coordinates at the prescribed division

Trmark 119–141 and trperiod 982–1013. Use the two ordinary restrictions
at the receiver to identify its lift. The resulting marked centre lives
on the same frame tower and reads every prescribed scalar coordinate
and every vertex on that lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Division

namespace BlockModel

attribute [local instance] PairPatch.ring PairPatch.alg

variable [IsAlgClosed k] [IsDomain T] {Y : Fin (n + (model G).dim) → T}
  (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f) {b₀ b : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b)

local notation "N₁" => C.P.Cover B.ring
local notation "X₀" => R.spread (F.level b₀)

/-- The equality of the generic variables with the chart coordinates
can be checked once on the original spread. -/
theorem at_point
    (hy : ∀ i, R.M.D.toSpread (R.y i) = B.spreadChart (MvPolynomial.X i))
    (v : O.R →ₐ[k] k) (hv : IsUnit (v C.P.d))
    (x : Sol (Fractions.lift C.P.d v hv).toRingHom N₁) (i : Fin (n + (model G).dim)) :
    x ((X₀).base (R.y i)) = C.P.values.atPoint v hv i := by
  change x (C.P.fromSpread B.ring (R.M.D.toSpread (R.y i))) = _
  rw [hy, Centre.spreadChart, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  rw [C.P.fromSpread_apply, Sol.commutes]
  rfl

variable {J₀ I₀ : Type} {slot : J₀ → O.R} {δ : I₀ → O.R}
  (A : PairPatch O C.P.d slot δ)

local notation "m" => A.plus.toRingHom
local notation "L₀" => Pullback.Cover m N₁
local notation "inc" => algebraMap A.A L₀

/-- Both identities from the corrected tape are used at the same
point. The whole marking base, the vertices and the scalar values
are those of a single lift of the division. -/
theorem marked_at_division
    (hy : ∀ i, R.M.D.toSpread (R.y i) = B.spreadChart (MvPolynomial.X i))
    (v : O.R →ₐ[k] k) (χ : k →+* qbar) (qb : L₀ →+* qbar)
    (hl : qb.comp ((inc).comp A.left.toRingHom) = χ.comp v.toRingHom)
    (hr : qb.comp ((inc).comp A.right.toRingHom) = χ.comp O.origin.toRingHom) :
    let M := R.marked F h₀ hb (qb.comp ((Pullback.fromCover m N₁).comp (X₀).base))
    ∃ hv : IsUnit (v C.P.d), ∃ x : Sol (Fractions.lift C.P.d v hv).toRingHom N₁,
      qb.comp (Pullback.fromCover m N₁) = χ.comp x.toRingHom ∧
      M.q = (χ.comp x.toRingHom).comp (X₀).base ∧
      (∀ j, M.q (R.M.centre j) = χ (x (C.P.fromSpread B.ring (C.w j)))) ∧
      ∀ i, M.q (R.y i) = χ (C.P.values.atPoint v hv i) := by
  intro M
  obtain ⟨hv, x, hx, _⟩ := A.division_lift N₁ v χ qb hl hr
  have h (u : R.M.D.R) : M.q u = χ (x ((X₀).base u)) :=
    RingHom.congr_fun hx ((X₀).base u)
  refine ⟨hv, x, hx, RingHom.ext h, fun j => ?_, fun i => ?_⟩
  · exact (h _).trans (congrArg (fun z => χ (x z)) ((X₀).base_centre j))
  · exact (h _).trans (congrArg χ (R.at_point (b₀ := b₀) F hy v hv x i))

/-- Read the origin in the priced chart and the division in the
same frame tower, using the two restrictions to the marked base. -/
theorem marked_at_pair
    (hy : ∀ i, R.M.D.toSpread (R.y i) = B.spreadChart (MvPolynomial.X i))
    (v : O.R →ₐ[k] k) (hv : IsUnit (v C.P.d)) (χ : k →+* qbar)
    (pair : Sol C.P.zeroPoint N₁ ≃ Sol (Fractions.lift C.P.d v hv).toRingHom N₁)
    (x : Sol C.P.zeroPoint N₁) (qa qb : L₀ →+* qbar)
    (ha : qa.comp ((Pullback.fromCover m N₁).comp (X₀).base) =
      (χ.comp x.toRingHom).comp (X₀).base)
    (hb' : qb.comp ((Pullback.fromCover m N₁).comp (X₀).base) =
      (χ.comp (pair x).toRingHom).comp (X₀).base) :
    let π := (Pullback.fromCover m N₁).comp (X₀).base
    let M₀ := R.marked F h₀ hb (qa.comp π)
    let M₁ := R.marked F h₀ hb (qb.comp π)
    M₀ = (X₀).levelAt χ x R.cusp_mem (F.level b) (F.reduces h₀ hb) ∧
    M₁ = R.marked F h₀ hb ((χ.comp (pair x).toRingHom).comp (X₀).base) ∧
    (∀ j, M₀.q (R.M.centre j) = χ (C.P.fibreEquiv B.ring x (C.w j))) ∧
    (∀ j, M₁.q (R.M.centre j) = χ (pair x (C.P.fromSpread B.ring (C.w j)))) ∧
    (∀ i, M₀.q (R.y i) = χ (C.P.values.atPoint O.origin
      (isUnit_iff_ne_zero.mpr C.P.regular) i)) ∧
    ∀ i, M₁.q (R.y i) = χ (C.P.values.atPoint v hv i) := by
  intro π M₀ M₁
  refine ⟨(congrArg (R.marked F h₀ hb) ha).trans (R.marked_atLift F h₀ hb χ x),
    congrArg (R.marked F h₀ hb) hb', fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · exact (RingHom.congr_fun ha _).trans ((X₀).atLift_centre χ x j)
  · exact (RingHom.congr_fun hb' _).trans (congrArg (fun z => χ (pair x z))
      ((X₀).base_centre j))
  · exact (RingHom.congr_fun ha _).trans (congrArg χ (R.at_point (b₀ := b₀) F hy O.origin
      (isUnit_iff_ne_zero.mpr C.P.regular) x i))
  · exact (RingHom.congr_fun hb' _).trans (congrArg χ (R.at_point (b₀ := b₀) F hy v hv
      (pair x) i))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
