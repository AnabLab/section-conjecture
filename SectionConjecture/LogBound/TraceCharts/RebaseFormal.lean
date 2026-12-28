import SectionConjecture.LogBound.TraceCharts.SheetRay
import SectionConjecture.LogBound.TraceCharts.RebaseRoute

/-!
# Equality of the formal gates under rebasing

In the label comparison the Taylor lift stays fixed. Precomposition
with the change on the translated cover preserves its increments on
the moving chart. The graph comparison preserves all visits, so the
formal rows themselves are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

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

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable {b₀ N₀ d₀ : ℕ} {Port : Type} {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ n₁ : ℕ} {q₁ : ℝ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)

local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "M₀" => R.marked (frames blk) h₀ x.moving.hi (RingHom.comp (xb u) R.coverBase)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable {ink : Ink ((R.M.D.coords R.M.line R.M.cusp
    (BlockFrames.level (frames x.moving.i) b₀)).Var)} (hlit : x.LitAt u h₀ ink)

local notation "levelL" => R.lineLevel (frames blk) (levels blk)

omit [DecidableEq Λ₀] [DecidableEq J] in
private theorem same_gate {J₁ : Type} [Fintype J₁] {p p' : R.M.D.R →+* qbar} (hp : p = p')
    {γ γ' : Fin (x.moving.l + 1) → (levelL).A →+* Puiseux J₁ qbar} (hγ : γ = γ') :
    gate (R := Puiseux J₁ qbar) (M := R.marked (frames blk) h₀ x.moving.hi p)
      HahnSeries.C x.moving.act x.moving.d x.moving.m x.moving.shear γ =
    gate (R := Puiseux J₁ qbar) (M := R.marked (frames blk) h₀ x.moving.hi p')
      HahnSeries.C x.moving.act x.moving.d x.moving.m x.moving.shear γ' := by
  subst p' γ'
  rfl

set_option maxHeartbeats 400000 in
/-- Keep the formal moving gate, including the substituted root at
every visit, while changing the scalar embedding used on the graph. -/
theorem formal_eq {v : Towers →+* qbar}
    (hv : R.SameReadings paths frames levels u v)
    (π' : N₁ →+* A₁) (hπ : π.comp R.coverBase = π'.comp R.coverBase)
    {ink' : Ink (U₀).Var} (hlit' : x.LitAt v h₀ ink') :
    x.formal u h₀ L₁ π u₁ hlit = x.formal v h₀ L₁ π' u₁ hlit' := by
  unfold formal
  refine same_gate x h₀ hv.1 ?_
  funext j
  refine RingHom.ext fun f => ?_
  let read (d : R.M.D.R →+* A₁) (χ : (levelL).A →+* Puiseux (U₀).Var qbar) :=
    (u₁.plug (L₁.increments U₀ d)).run (χ f)
  exact congrArg₂ read hπ
    (R.sampledRoute_eq paths frames levels hv blk h₀ x.moving.hi x.moving.pr x.moving.g
      x.moving.shear j)

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
