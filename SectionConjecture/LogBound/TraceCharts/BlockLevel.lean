import SectionConjecture.LogBound.LegendreBlock.BlockFrames
import SectionConjecture.LogBound.TraceCharts.BlockModel
import SectionConjecture.LogBound.TraceCharts.RouteCentre

/-!
# The marked chart of the actual block

Trmark 189–209. Use the same integral system at all the levels
and all the centres. The pass and the frames may be prescribed
before selecting the lift. The bottom keeps the original spread.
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

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

/-- One rational block pair works over every model field.
No enlargement of the spread is required for its parameter. -/
theorem rational :
    Nonempty (LegendreBlock.Pair ((2 : (⊥ : IntermediateField ℚ ℂ))⁻¹)) :=
  pair_exists (by norm_num)

/-- Pull the chosen pair back along the actual coordinates. -/
theorem exists_frames (a : LegendreBlock.Pair (2 : E)⁻¹) (le : E ≤ R.hall.E) (i : A) :
    ∃ f : Pass R.cage.W (chart (2 : E)⁻¹).U,
      f.toHom = (R.holes.common E).toChart (H := R.hall) le i ∧
      f.ψ ((chart (2 : E)⁻¹).open.X none) = R.M.line.w ∧
      f.ψ ((chart (2 : E)⁻¹).open.X (some ())) =
        algebraMap R.M.D.R R.M.line.B (R.y i) ∧
      Nonempty (BlockFrames R.cage a f) :=
  Holes.block_pass (H := R.hall) (P := R.cage) R.holes le a i

/-- One Legendre pair and one pass per coordinate, over the same
domain. The pair can be fixed over the rationals, before the model. -/
theorem simultaneous (a : LegendreBlock.Pair (2 : E)⁻¹) (le : E ≤ R.hall.E) :
    ∃ (f : A → Pass R.cage.W (chart (2 : E)⁻¹).U)
      (_ : ∀ i, BlockFrames R.cage a (f i)), ∀ i,
      (f i).toHom = (R.holes.common E).toChart (H := R.hall) le i ∧
      (f i).ψ ((chart (2 : E)⁻¹).open.X none) = R.M.line.w ∧
      (f i).ψ ((chart (2 : E)⁻¹).open.X (some ())) =
        algebraMap R.M.D.R R.M.line.B (R.y i) := by
  choose f hf using R.exists_frames a le
  exact ⟨f, fun i => (hf i).2.2.2.some, fun i => ⟨(hf i).1, (hf i).2.1, (hf i).2.2.1⟩⟩

variable {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f) {b₀ b : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b)

local notation "S" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)

/-- The chart at an arbitrary algebraic centre. Its frame data
is independent of the chosen centre. -/
def marked (u : R.M.D.R →+* qbar) : MarkedChart S :=
  letI : ConnectedSpace (PrimeSpectrum (S).C.B) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum R.cage.W.A))
  markedChart S (a.good.integral.pull f).onAnchorZ h₀ hb (F.frames b₀)
    (F.level b) (F.frames b) u (by
      intro i hi hn
      have h := ((R.M.line.sep R.M.cusp R.cusp_mem i hi hn).map u).ne_zero
      exact sub_ne_zero.mp ((map_sub u R.M.cusp i) ▸ h))

/-- At a lift of the origin the marked chart is the chart used by
the route estimates, including its root order and frames. -/
theorem marked_atLift (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring)) :
    let X := R.spread (F.level b₀)
    R.marked F h₀ hb (X.atLift χ x) =
      X.levelAt χ x R.cusp_mem (F.level b) (F.reduces h₀ hb) := rfl

/-- The same bottom supports every higher level, and keeps the
prescribed vertices and the original zero section. -/
theorem adapted (b₀ : ℕ) :
    (R.M.D.coords R.M.line R.M.cusp (F.level b₀)).Adapted ∧
    (R.spread (F.level b₀)).toSpread = R.M.D.toSpread ∧
    (R.spread (F.level b₀)).centre = R.M.centre :=
  ⟨R.M.D.adapted _ _ _, rfl, rfl⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
