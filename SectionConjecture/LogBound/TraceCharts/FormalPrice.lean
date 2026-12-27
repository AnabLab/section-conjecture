import SectionConjecture.LogBound.TraceCharts.GraphField
import SectionConjecture.LogBound.MovingGates.StoredDepth

/-!
# The two local price tests for a physical moving gate

Trmark 265–282, 465–483 and trmean 217–250. Use one fitted price for
the actual receiver substitution. Its main slope bounds both retained
coordinates and the descended coefficients of the gate and its inverse.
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
variable {b₀ N₀ d₀ : ℕ} {Port : Type}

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
local notation "marks" => R.sampledRoute paths frames levels u blk h₀ x.moving.hi
  x.moving.pr x.moving.g x.moving.shear

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

variable {F : Type} [Field F] [NumberField F]

/-- The same strict depth estimate gives the chart price and the stored
moving gate required by `BlockModel.at_marked`. The markings may use
any of the allowed changes of frame. -/
theorem formal_price {w : Ink ((R.M.D.coords R.M.line R.M.cusp
    (BlockFrames.level (frames x.moving.i) b₀)).Var)}
    (hl : x.LitAt u h₀ w) {e : J₁ → ℕ+} {w' : Ink J₁}
    (hf : (s₁).Fits (rootOrders M₀ U₀) e none w w')
    {C₁ : ℕ} (hm : x.moving.m = C₁ * x.moving.d)
    (φ : F →+* qbar) (hφ : ∀ i y j, (((marks) i).1 y).coeff j ∈ Set.range φ)
    (hU : ∀ j ∈ (s₁).moved, ∀ a, ((s₁).U j).coeff a ∈ Set.range φ)
    (τ : qbar →+* ℂ) (S : J₁ → ℝ) (hS : ∀ j, w'.s (Emb.ofCompleted none τ) < S j) :
    ∃ chart : x.RayPrice u h₀ τ (S d₁.sigma) (S d₁.cusp),
      ∃ price : GrowthBudget F e, Stored φ price (x.formal u h₀ L₁ π u₁ chart.lit) ∧
        ∀ j, price.h none (τ.comp φ) j < S j := by
  refine ⟨x.rayPriceOfLit u h₀ roomRadii w hl τ (hf.main _) (hS _) (hS _), ?_⟩
  obtain ⟨price, hp, h⟩ := stored_subst_depth
    (hl x.moving.pr x.moving.shear marks) hf x.moving.act x.moving.shear hm φ hφ hU
  exact ⟨price, hp, fun j => (h τ j).trans_lt (hS j)⟩

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
