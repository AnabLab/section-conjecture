import SectionConjecture.LogBound.TraceCharts.SheetAssignRay

/-!
# Route prices on the sampled rooms

Trmark 465–483 and trmean 217–250. At each vertex take the
local radius for the actual simultaneous lift. One upper bound on
the complex slope of the route pays for both moving coordinates.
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
open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

/-- The local convergence statement for the marked rooms. A single radius at a
given lift works for all functions and all mixed markings off the root divisor. -/
def RoomRadii : Prop :=
  ∀ {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U) (τ : qbar →+* ℂ),
    ∃ r > 0, ∀ w : U.Var → ℂ, (∀ i, ‖w i‖ < r) →
      (∀ x, ∃ b : U.Var → ℂ, Absolute τ b (RoomEndpoint.series L x) ∧
        ∀ i, ‖w i‖ < ‖b i‖) ∧
      (∀ x, Absolute τ w (RoomEndpoint.series L x)) ∧
      (w none ≠ 0 → ∀ f, Absolute τ w (L.marking f))

variable {b₀ N₀ d₀ : ℕ} {Port : Type}
local notation "xb₀" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)

local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u blk j
local notation "lift" j => R.roomLift (frames blk) (levels blk) j h₀ x.moving.hi (xb₀ u) (sheet j)

/-- Turn the simultaneous route estimate into a price for the leaf, keeping
the given ink so its global budget and other local estimates still apply. -/
def rayPriceOfLit (rooms : RoomRadii) (w : Ink (U₀).Var) (hl : x.LitAt u h₀ w)
    (τ : qbar →+* ℂ) {D pσ pκ : ℝ} (hw : w.s (Emb.ofCompleted none τ) ≤ D)
    (hσ : D < pσ) (hκ : D < pκ) : x.RayPrice u h₀ τ pσ pκ where
  ink := w
  lit := hl
  sigma := ((w.hs _ _).trans hw).trans_lt hσ
  cusp := ((w.hs _ _).trans hw).trans_lt hκ
  small j := by
    obtain ⟨r, hr, h⟩ := rooms (lift j) τ
    exact ⟨r, hr, fun z hz => (h z hz).2⟩

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
