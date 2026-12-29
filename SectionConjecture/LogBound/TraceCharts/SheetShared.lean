import SectionConjecture.LogBound.TraceCharts.SheetMatrices

/-!
# Complex moving values at two observations

Trmean 217–250. Move between two observations with the same
outer data. Compare only their two distinguished coordinates and
the chosen algebraic root. All intermediate labels are retained.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples TraceRows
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
  {c₁ : RowLaws.Parameters} {ι₁ : Type} {g : ℕ}
  (m : MarkedRows hk b₁ j₁ n₁ q₁ (c₁.ordinary + c₁.privateDim))
  (m' : MarkedRows hk b₁ j₁ n₁ q₁ (c₁.ordinary + c₁.privateDim))

open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (h₀ : 1 ≤ b₀) [NeZero d₀] {s₀ : Slots c₁ g} (o : s₀.Outer b₁)
  (a a' : ι₁) (t t' : UnitAddTorus (Fin g))
  {iσ iκ : m.L} {jσ jκ : m'.L} {ρ ρ' : ℝ}

local notation "x₁" => s₀.recover b₁ (o, a, t)
local notation "x₂" => s₀.recover b₁ (o, a', t')

/-- The table of moving samples is the same on both rows of the
comparison whenever the readings use the two common slots. -/
theorem movingValue_shared {ζ : m.K} {ζ' : m'.K}
    (hζ : IsPrimitiveRoot ζ d₀) (hζ' : IsPrimitiveRoot ζ' d₀) (hz : m.ι ζ = m'.ι ζ')
    (h₁ : SharedSlot s₀ m m' iσ jσ) (h₂ : SharedSlot s₀ m m' iκ jκ)
    (hne : iσ ≠ iκ) (hne' : jσ ≠ jκ)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < m.S j →
      ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀)))
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : m'.L → ℂ) ρ', ∀ j, H₀ * (1 + L₀) < m'.S j →
      ‖scale m'.e m'.S j z‖ ^ (m'.e j).val < exp (-H₀ * (1 + L₀)))
    (hσ : m.e iσ = 1) (hs : H₀ * (1 + L₀) < m.S iσ) (hk' : H₀ * (1 + L₀) < m.S iκ)
    (hκ : (m.e iκ).val = Nat.card (Γ (levels x.moving.i)))
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ) (u : Towers →+* ℂ)
    (hb : R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u)
    (l : Fin N₀) (r : Fin d₀) :
    x.movingValue m x₁ hζ h₀ iσ iκ ρ b u l r =
      x.movingValue m' x₂ hζ' h₀ jσ jκ ρ' b u l r := by
  have hw : cuspPhase m x₁ hζ = cuspPhase m' x₂ hζ' := Subtype.ext (congrArg o.1.1 hz)
  have hσ₀ := h₁.tint_eq o a a' t t'
  have hκ₀ := h₂.tint_eq o a a' t t'
  obtain ⟨-, -, -, -, he, hS⟩ := h₁
  obtain ⟨-, -, -, -, he', hS'⟩ := h₂
  unfold movingValue
  rw [← hw]
  exact R.movingSample_eq paths frames levels b x.moving.i h₀ x.moving.hi x.moving.v
    x.moving.pr x.moving.g x.moving.q₀ (palette m x₁).1.1 x.moving.act x.moving.d x.moving.m
    x.moving.shear (cuspPhase m x₁ hζ) m.e m.S iσ iκ ρ (palette m x₁).2
    x.moving.v m'.e m'.S jσ jκ ρ' (palette m' x₂).2 u hb hρ hr hσ hs hk' hρ' hr'
    (he.symm.trans hσ) (hs.trans_eq hS) (hk'.trans_eq hS') hκ (by rw [← he']; exact hκ)
    hne hne' hσ₀ hκ₀ l r

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
