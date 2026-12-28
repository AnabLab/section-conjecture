import SectionConjecture.LogBound.TraceCharts.BlockReadingRay
import SectionConjecture.LogBound.TraceCharts.PathIncrements
import SectionConjecture.LogBound.TraceCharts.RouteSample
import SectionConjecture.LogBound.TraceCharts.SeedDiscs

/-!
# The ordinary displacement in a sampled disc

Trmean 243–250. Pull the bottom chart through the cover into
the ordinary chart. Compare its ordinary readings against the
moving sigma-disc on the very same graph point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)

local notation "N₁" => C.P.Cover B.ring

open LocalSplitting Receiver Specialize

variable (F : SeedFrames R.cage.W) (b₀ : ℕ)
  {k₀ I₀ R₀ Z : Type} [CommRing k₀] [CommRing R₀] [Algebra (MvPolynomial I₀ k₀) R₀]
  [Fintype Z] {q₀ : R₀ →+* qbar} {η : I₀ → Option Z} (l : Receiver.Lift k₀ q₀ η)
  {J₀ : Type} [Fintype J₀] {E₀ : IntermediateField ℚ qbar} {d : Axes J₀}
  (u : Axes.Inputs d E₀ Z) (τ : qbar →+* ℂ) (π : C.P.Cover B.ring →+* R₀)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "π₀" => π.comp R.coverBase
local notation "s₀" => u.plug (l.increments U₀ π₀)

/-- Each coordinate of the sampled disc has the prescribed increment.
The ordinary readings only need to agree on the translated cover. -/
theorem discAt_plug {H₀ L₀ : ℝ} (graph : C.P.Cover B.ring →+* ℂ)
    (b : ℂ → R.M.D.R →+* ℂ)
    (hb : R.seedDiscAt H₀ L₀ graph b)
    (z : J₀ → ℂ) (hs : ‖z d.sigma‖ < exp (-H₀ * (1 + L₀)))
    (ha : ∀ x : N₁, Absolute τ z (l.read u (π x)))
    (he : ∀ x : N₁, eval τ z (l.read u (π x)) = graph x) :
    ∀ j, b (z d.sigma) ((U₀).u j) =
      τ (q₀ ((π₀) ((U₀).u j))) + subPt s₀ τ z (some j) := by
  intro j
  have hi := along_sigma R.M.D (hb.2 _ hs).1
    (hb.2 0 (by rw [norm_zero]; exact Real.exp_pos _)).1 j
  rw [hb.1] at hi
  change b (z d.sigma) ((U₀).u j) = graph (R.coverBase ((U₀).u j)) +
    if j = 0 then z d.sigma else 0 at hi
  rw [hi]
  by_cases hj : j = 0
  · subst j
    have hm : some 0 ∉ (s₀).moved := fun hh => ((Axes.mem_moved U₀ _).mp hh).2 rfl
    have hs₀ : R.coverBase ((U₀).u 0) = 0 := by
      change C.P.fromSpread B.ring (R.M.D.toSpread (R.M.D.ψ Polynomial.X)) = 0
      rw [R.M.D.toSpread_ψ, eval_X, map_zero, map_zero]
    have hπ : (π₀) ((U₀).u 0) = 0 := (congrArg π hs₀).trans (map_zero π)
    rw [hπ, hs₀, map_zero, map_zero, map_zero, ite_eq_left rfl, subPt, ite_eq_right hm]
    rfl
  rw [ite_eq_right hj, add_zero]
  exact ((eval_plug_coord l u τ U₀ π₀ z j hj (ha _)).trans (he _)).symm

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type}
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

local notation "xb" => R.coverReading paths frames levels vertices

open LocalSplitting Receiver Specialize

variable (i : Λ₀) (b₀ : ℕ)
  {k₀ I₀ R₀ Z : Type} [CommRing k₀] [CommRing R₀] [Algebra (MvPolynomial I₀ k₀) R₀]
  [Fintype Z] {q₀ : R₀ →+* qbar} {η : I₀ → Option Z} (l : Receiver.Lift k₀ q₀ η)
  {J₀ : Type} [Fintype J₀] {E₀ : IntermediateField ℚ qbar} {d : Axes J₀}
  (u : Axes.Inputs d E₀ Z) (τ : qbar →+* ℂ) (π : C.P.Cover B.ring →+* R₀)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "π₀" => π.comp R.coverBase
local notation "s₀" => u.plug (l.increments U₀ π₀)

/-- Each coordinate of the sampled disc has the prescribed increment.
The ordinary readings only need to agree on the translated cover. -/
theorem discAt_plug {H₀ L₀ : ℝ} (graph : Joint →+* ℂ)
    (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : R.discAt paths frames levels vertices H₀ L₀ b graph)
    (z : J₀ → ℂ) (hs : ‖z d.sigma‖ < exp (-H₀ * (1 + L₀)))
    (ha : ∀ x : N₁, Absolute τ z (l.read u (π x)))
    (he : ∀ x : N₁, eval τ z (l.read u (π x)) = xb graph x) :
    ∀ j, b graph (z d.sigma) ((U₀).u j) =
      τ (q₀ ((π₀) ((U₀).u j))) + subPt s₀ τ z (some j) := by
  exact R.toSeedLine.discAt_plug (frames i).toSeedFrames b₀ l u τ π
    (xb graph) (b graph) hb z hs ha he

end BlockModel
end SectionConjecture.LogBound.TraceCharts
