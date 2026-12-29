import SectionConjecture.LogBound.TraceCharts.GraphRay
import SectionConjecture.LogBound.TraceCharts.SheetMatrices

/-!
# The formal and complex readings of a physical point leaf

Trmark 465–483 and trmean 217–250. Use the actual route above
the algebraic marking of this row. Its centre can differ from
the reference centre of the moving atom.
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
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {b₀ N₀ d₀ : ℕ} {Port : Type} {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ n₁ : ℕ} {q₁ : ℝ}
  {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m : MarkedRows hk b₁ j₁ n₁ q₁ (c₁.ordinary + c₁.privateDim))
  (a₁ : Arch c₁ b₁ ι₁)
  {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)

local notation "ob" => palette m a₁

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀) {iσ iκ : m.L} {ρ : ℝ}

local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "M₀" => R.marked (frames blk) h₀ x.moving.hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (BlockFrames.level (frames blk) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u blk j
local notation "lift" j => R.roomLift (frames blk) (levels blk) j h₀ x.moving.hi (xb u) (sheet j)
local notation "marks" => R.sampledRoute paths frames levels u blk h₀ x.moving.hi
  x.moving.pr x.moving.g x.moving.shear

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

/-- One set of prices for all the markings over this centre. -/
abbrev LitAt (ink : Ink (U₀).Var) : Prop :=
  ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
    (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ

variable {ink : Ink ((R.M.D.coords R.M.line R.M.cusp
    (BlockFrames.level (frames x.moving.i) b₀)).Var)} (hlit : x.LitAt u h₀ ink)

/-- Substitute the receiver increments into the actual marked route of this leaf. -/
def formal : Air J₁ qbar x.moving.Port :=
  let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
  gate (M := M₀) HahnSeries.C x.moving.act x.moving.d x.moving.m x.moving.shear fun j =>
    substMarking s₁ ((marks) j).1
      (fun f => (hlit x.moving.pr x.moving.shear marks j).2.rooted s₁ hkeep f)

local notation "τ₀" => (ob).1.1

set_option maxHeartbeats 400000 in
/-- Local evaluation for the endpoint assignment. The same germ
works for all Fourier arguments on both registers. -/
theorem movingValue_ray [NeZero d₀]
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = (τ₀).comp u)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π = xb u)
    (hπ : ∀ y ∈ D₀, (readPoint L₁ u₁ τ₀ y).comp π = xb (graph y))
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < m.S l →
      ‖scale m.e m.S l z‖ ^ (m.e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : m.e iσ = 1) (hs : H₀ * (1 + L₀) < m.S iσ) (hk : H₀ * (1 + L₀) < m.S iκ)
    (hκ : (m.e iκ).val = Nat.card (Γ (levels blk)))
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ₀ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ₀ z ((lift j).marking f)))
    (hs' : ink.h (Emb.ofCompleted none τ₀) (some 0) < m.S iσ)
    (hk' : ink.h (Emb.ofCompleted none τ₀) none < m.S iκ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ψ : J₁ ↪ m.L) (hψ : ψ d₁.sigma = iσ) (hψ' : ψ d₁.cusp = iκ)
    (y : J₁ → ℂ) (hy : ∀ j ∈ d₁.free, y j = tint m.e m.S (ob).2 (ψ j)) :
    let G := x.formal u h₀ L₁ π u₁ hlit
    ∀ᶠ t : ℂ in 𝓝 0, ∀ l : Fin N₀, ∀ k : Fin d₀,
      let w := ordinaryRay d₁ (FourierPump.read iσ iκ (cuspPhase m a₁ hζ)
        (tint m.e m.S (ob).2) l k ∘ ψ) t
      ∃ H : AbsoluteGate τ₀ w G,
        x.movingValue m a₁ hζ h₀ iσ iκ ρ b (graph (t • y)) l k = evalUnit τ₀ w G H :=
  R.graphGate_read_ray paths frames levels u blk h₀ x.moving.hi x.moving.pr x.moving.g
    L₁ π u₁ τ₀ graph hstart hD hgraph hp hπ b hb hρ hr hσ hs hk hκ hlit hsmall
    (cuspPhase m a₁ hζ) (ob).2 x.moving.q₀ x.moving.act x.moving.d x.moving.m x.moving.shear
    hs' hk' hf ψ hψ hψ' y hy

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
