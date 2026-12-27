import SectionConjecture.LogBound.TraceCharts.MovingCloud

/-!
# The moving part of one atom on the joint sheet

Trmean 217–250. Each atom uses one level of one block of the
joint graph. The route records all occurrences, including repeats.
The representation, the shears, the jet orders and the port set
can vary from one atom to the next.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows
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
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

/-- The data of one complex moving gate. These data determine its
port set before any displacement or choice of Fourier arguments. -/
structure MovingAtom (b₀ : ℕ) where
  /-- The block and level used by this occurrence. -/
  i : Λ₀
  /-- The selected level lies above the bottom. -/
  hi : b₀ ≤ levels i
  /-- A reference centre for the level frames. -/
  v : R.M.D.R →+* qbar
  /-- Number of steps in the route. -/
  l : ℕ
  /-- The successive named vertices, including both endpoints. -/
  pr : Fin (l + 1) → J
  /-- Change of marking attached to each vertex. -/
  g : J → Γ (levels i)
  /-- Fallback for continuation, unused at the actual samples. -/
  q₀ : (levelAt i).A →+* ℂ
  /-- The finite set of string labels. -/
  Y₀ : Type
  [fintypeLabels : Fintype Y₀]
  [decLabels : DecidableEq Y₀]
  /-- Transport on the string labels. -/
  act : (Γ (levels i)) → Equiv.Perm Y₀
  /-- Moving order. -/
  d : ℕ
  /-- Auxiliary order for the polynomial expansion. -/
  m : ℕ
  /-- The intermediate permutations of the labels. -/
  shear : Fin (l + 1) → Equiv.Perm Y₀

namespace MovingAtom

attribute [instance] fintypeLabels decLabels

variable {R paths frames levels} {b₀ : ℕ} (x : R.MovingAtom paths frames levels b₀)

/-- Ports of the atom in both the formal and the complex gates. -/
abbrev Port := x.Y₀ × Bool × Fin x.d

variable (h₀ : 1 ≤ b₀)
  (b : ((⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
  (τ : qbar →+* ℂ) (ω : Circle)
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ) (θ : Λ → Circle)
  {N₀ d₀ : ℕ}

/-- Read this atom on the common sheet with the indicated sigma
and cusp phases. -/
def value (u : Towers →+* ℂ) (a : Fin N₀) (r : Fin d₀) :
    (Matrix x.Port x.Port ℂ)ˣ :=
  R.movingSample paths frames levels b x.i h₀ x.hi x.v x.pr x.g x.q₀ τ x.act
    x.d x.m x.shear ω e W iσ iκ ρ θ u a r

/-- Holomorphicity on the graph for a fixed pair of phases. -/
theorem holo {I₀ : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)} {ρ₀ : ℝ}
    (u : (I₀ → ℂ) → Towers →+* ℂ) (hV : IsOpen V₀)
    (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (hb : ∀ z ∈ V₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels x.i))) (a : Fin N₀) (r : Fin d₀) :
    Holo V₀ fun z => (x.value h₀ b τ ω e W iσ iκ ρ θ (u z) a r).val :=
  R.holo_movingSample paths frames levels b x.i h₀ x.hi x.v x.pr x.g x.q₀ τ x.act
    x.d x.m x.shear ω e W iσ iκ ρ θ u hV hu hb hρ hlt hr hσ hs hk hκ a r

end MovingAtom
end BlockModel
end SectionConjecture.LogBound.TraceCharts
