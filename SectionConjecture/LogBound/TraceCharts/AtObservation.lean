import SectionConjecture.LogBound.TraceCharts.SheetRows

/-!
# The physical observation of a marked list

Trmark 437–483. The identification of slots and tints is made
before transporting a single graph reading. All stored arithmetic
rows use the original marks and lifted points.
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
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m m' : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) q₁
    (c₁.ordinary + c₁.privateDim))
  [NeZero N₀] [NeZero d₀] {ζ : m.K}

variable (jσ jκ : m.L) {g : ℕ} {s₀ : Slots c₁ g} (o₀ : s₀.Outer b₁)
  (a' : ι₁) (t' : UnitAddTorus (Fin g))
variable (u v : Term (Atom I₁ J₁))
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "obs₂" => s₀.recover b₁ (o₀, a', t')
local notation "endpoint" => palette m' obs₂
local notation "point₀" => tint m'.e m'.S (Prod.snd (palette m' obs₂))

variable {k₁ A₁ X₁ I₂ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)

local notation "τ₀" => (endpoint).1.1

set_option maxHeartbeats 400000 in
/-- The slot, mode and storage data needed for the physical observation
of one list on the common sheet. -/
def AtObservation {μ : Type} (order : Fin count₀ ≃ μ × Fin w₀)
    (mark : μ → Towers →+* qbar) (p₁ : μ → A₁ →+* qbar)
    (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η) (y : Z → ℂ) : Prop :=
  ∃ (φ : Fin w₀ → I₁ → Z ↪ m'.L) (φ' : Unit ↪ m'.L) (js jc : m'.L)
    (ζ' : m'.K) (h : IsPrimitiveRoot ζ' d₀),
    jσ ≠ jκ ∧ js ≠ jc ∧ SharedSlot s₀ m m' jκ jc ∧ SharedSlot s₀ m m' jσ js ∧
    φ' () = jc ∧ m.ι ζ = m'.ι ζ' ∧
    ∃ ρ' : ℝ, 1 < ρ' ∧
      (∀ z ∈ ball (0 : m'.L → ℂ) ρ', ∀ j, H₀ * (1 + L₀) < m'.S j →
        ‖scale m'.e m'.S j z‖ ^ (m'.e j).val < exp (-H₀ * (1 + L₀))) ∧
      (∀ i c, φ i c d₁.sigma = js) ∧ (∀ i c, φ i c d₁.cusp = jc) ∧
      (∀ i c j, j ∈ d₁.free → y j = tint m'.e m'.S (endpoint).2 (φ i c j)) ∧
      ∃ (chart : ∀ i c,
          (leaf (order i).2 c).RayPrice (mark (order i).1) h₀ τ₀ (m'.S js) (m'.S jc))
        (first second : Fin count₀ → (Block bank.W.gen.portLayout m'.L m'.K)ˣ)
        (hY : bank.sites.Nonempty),
        R.SheetRows (c₁ := c₁) paths frames levels h₀ leaf m' u v perm present future C₁ C₂
          π u₁ order mark p₁ L₁ τ₀ φ φ' js jc h chart first second hY

end BlockModel
end SectionConjecture.LogBound.TraceCharts
