import SectionConjecture.LogBound.TorusLevels.FareTable
import SectionConjecture.LogBound.TraceCharts.LetterFares

/-!
# The two tables of an issued letter

Trmean 190–205 and 217–250. The moving table is formed directly from the
marked lift. Each row is a vertex and a change of frame. Its series is
the homomorphism in the actual sampled route. The seed uses its original
markings and reference centre. The two slots of the bank are chosen later.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.MovingLeaf.Seed

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts MovingGates FullRows TateSeeds HSlots
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {W : Coords S} (v : Seed M W)
  (fit : v.r.Fit M)

/-- Project the seed to the data which determine its price. -/
def table : SeedTable where
  S := S
  M := M
  W := W
  route := v.r.withShear (fun _ => Equiv.refl Unit)
  fit := ⟨fit.clear, fit.pitch, fit.zero, fit.one⟩
  γ := v.γ

/-- Use the price of the erased route on this seed at its actual order. -/
theorem table_stored (r : ℕ) (hm : v.m = r * v.D) {F : Type} [Field F] [NumberField F]
    (φ : F →+* qbar) (e : Unit → ℕ+) (he : e () = M.e)
    (hc : ∀ i y j, ((v.γ i).1 y).coeff j ∈ Set.range φ) :
    Stored φ (((v.table fit).price r).budget φ e () v.r.n r v.D) v.series := by
  unfold series
  rw [hm]
  exact (v.table fit).stored r v.ρ v.r.shear v.D v.rooted φ e he hc

end SectionConjecture.LogBound.OperandSheets.MovingLeaf.Seed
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

open OperandSheets HSlots
open CompositeHeights (Airy)

variable [Finite J]
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)
  {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁]
  {e : J₁ → ℕ+} {B₁ : Airy qbar} {n₁ : ℕ} {T₁ : Option Nat.Primes → Finset J₁}

section Block

variable (i : Λ₀) (hi : b₀ ≤ levels i)

local notation "V₀" => J × GL (Ix × Ix) (ZMod (2 ^ levels i))
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "M₀" => R.marked (frames i) h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))
local notation "single₀" v => R.sampledRoute paths frames levels u i h₀ hi
  (l := 0) (fun _ => Prod.fst v) (fun _ => Prod.snd v) (fun _ => Equiv.refl Unit)

/-- Build the whole table before any path, label type, position or degree
is selected. The field inclusions will only be used on the visited rows. -/
def sampledTable {w : Ink (U₀).Var}
    (hl : ∀ {l : ℕ} {Y₀ : Type} (j : Fin (l + 1) → J) (sh : Fin (l + 1) → Equiv.Perm Y₀)
      (γ : ((X₀).route j sh).Markings M₀ U₀), Lit w ((X₀).route j sh) γ)
    (fit : (s₁).Fits (rootOrders M₀ U₀) e none w
      ((s₁).after I₁ w (L₁.feasible U₀ (π.comp R.coverBase)).lowest B₁ n₁ T₁))
    (hT : ∀ p, T₁ p ⊆ d₁.free) : MovingTable J₁ := by
  have z := u₁.plug_zero (L₁.increments U₀ (π.comp R.coverBase)) w
    (L₁.feasible U₀ (π.comp R.coverBase)).lowest B₁ n₁ T₁ hT
  exact {
    S := R.M.D.bottom R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
    M := M₀
    W := U₀
    V := V₀
    γ := fun v => ((single₀ v) 0).1
    w := w
    lit := fun v _ => hl (l := 0) (fun _ => v.1) (fun _ => Equiv.refl Unit) (single₀ v) 0
    s := s₁
    e := e
    w' := (s₁).after I₁ w (L₁.feasible U₀ (π.comp R.coverBase)).lowest B₁ n₁ T₁
    fits := fit
    T := T₁
    zero := z.1
    kept := z.2 }

end Block

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))
variable {w : Ink (R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames x.moving.i) b₀)).Var} (hl : x.LitAt u h₀ w)
  (fit : x.Fitted u h₀ L₁ π u₁ w e B₁ n₁ T₁)
  (hT : ∀ p, T₁ p ⊆ d₁.free)

local notation "tbl" =>
  R.sampledTable paths frames levels u h₀ L₁ π u₁ blk x.moving.hi hl fit hT

/-- Read a walk in the precomputed alphabet. -/
def walk : Fin (x.moving.l + 1) → J × GL (Ix × Ix) (ZMod (2 ^ levels x.moving.i)) :=
  fun j => (x.moving.pr j, x.moving.g (x.moving.pr j))

/-- Store this issued letter at the price already selected for its walk. -/
theorem table_stored (r : ℕ) (hm : x.moving.m = r * x.moving.d)
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
    (hc : x.InField u h₀ L₁ π u₁ (Set.range φ)) :
    Stored φ (((tbl).price x.walk r).budget φ e d₁.cusp x.moving.l r x.moving.d)
      (x.formal u h₀ L₁ π u₁ hl) := by
  unfold formal
  rw [hm]
  exact (tbl).stored x.walk r x.moving.act x.moving.shear x.moving.d φ hc.1 hc.2

/-- The exact substituted slope and the designated zero coordinates are retained. -/
theorem table_ink (r : ℕ) :
    ((tbl).price x.walk r).zeros = T₁ ∧
    ((tbl).price x.walk r).ink = (s₁).after I₁ w
      (L₁.feasible U₀ (π.comp R.coverBase)).lowest B₁ n₁ T₁ :=
  ⟨(tbl).zeros x.walk r, (tbl).ink x.walk r⟩

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
