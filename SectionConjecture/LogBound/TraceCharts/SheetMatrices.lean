import SectionConjecture.LogBound.TraceCharts.SheetLeaf
import SectionConjecture.LogBound.TraceCharts.SeedOrbit

/-!
# The two matrices on a reference row

Trmean 217–250. Use the same primitive root and the same actual
observation for both factors. Only the moving matrix is a function
of the joint sheet. The seed does not depend on the sigma index.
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

/-- The actual image of the root of unity on the reference row. -/
def cuspPhase [NeZero d₀] : Circle :=
  ⟨(ob).1.1 (m.ι ζ), by
    change dist ((ob).1.1 (m.ι ζ)) 0 = 1
    rw [dist_zero_right]
    exact FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne d₀)
      (by rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one])⟩

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)

/-- The moving part of a window at the reference arguments. -/
def movingValue [NeZero d₀] (h₀ : 1 ≤ b₀) (iσ iκ : m.L) (ρ : ℝ)
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (u : Towers →+* ℂ) (a : Fin N₀) (r : Fin d₀) :
    (Matrix x.moving.Port x.moving.Port ℂ)ˣ :=
  x.moving.value h₀ b (ob).1.1 (cuspPhase m a₁ hζ) m.e m.S iσ iκ ρ (ob).2 u a r

/-- The seed part of a window with its original cusp phase. -/
def seedValue {ψ : Unit ↪ m.L} {iκ : m.L} (hψ : ψ () = iκ)
    {p₀ : GrowthBudget m.K (m.e ∘ ψ)} (hg : Stored m.ι p₀ x.seed)
    (hp : ∀ j, p₀.h none ((ob).1.1.comp m.ι) j ≤ m.S (ψ j))
    (_ : Fin N₀) (r : Fin d₀) : (Matrix x.XS x.XS ℂ)ˣ :=
  evalUnit (ob).1.1 _ x.seed (absolute_seed_cusp m a₁ hg hp hζ hψ r)

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
