import SectionConjecture.LogBound.TraceCharts.AtObservation
import SectionConjecture.LogBound.TraceCharts.SheetPoints

/-!
# Observation data from the original gate block

Trmark 437–483 and trmean 316–323. Keep the actual row, the
original port coordinates and the actual free-root slots. The
block budget gives storage after comparing the lifted gates.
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
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ M₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) ((units hk b₁ j₁).R * q₁)
    (c₁.ordinary + c₁.privateDim))
  (G₁ : GateBlock hk b₁ j₁ (R.sheetCount paths frames levels w₀)
    (c₁.ordinary + c₁.privateDim) M₁) (A₁₀ W₁ : ℝ) (hq : |q₁| ≤ M₁)
  [NeZero N₀] [NeZero d₀] {ζ : m.K}

variable (jσ jκ : m.L) {g : ℕ} {s₀ : Slots c₁ g} (o₀ : s₀.Outer b₁)
  (a' : ι₁) (t' : UnitAddTorus (Fin g))
variable (u v : Term (Atom I₁ J₁))
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "obs₂" => s₀.recover b₁ (o₀, a', t')
local notation "m₁" => G₁.marked A₁₀ W₁ hq
local notation "endpoint" => palette (m₁) obs₂

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {k₁ A₁ X₁ I₂ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)

local notation "τ₀" => (endpoint).1.1

set_option maxHeartbeats 400000 in
/-- Read the block in its prescribed order. Each letter reads the
ordinary variables from the same injection, and the independent
root assignment is taken directly from the recovered palette. -/
theorem at_marked {μ : Type} (order : Fin count₀ ≃ μ × Fin w₀)
    (mark : μ → Towers →+* qbar) (p₁ : μ → A₁ →+* qbar)
    (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
    (ψ : Z ↪ G₁.L) (ψ' : Unit ↪ G₁.L) (js jc : G₁.L) {ζ' : G₁.K}
    (h : IsPrimitiveRoot ζ' d₀) (hm : jσ ≠ jκ) (hm' : js ≠ jc)
    (hc : SharedSlot s₀ m (m₁) jκ jc) (hs : SharedSlot s₀ m (m₁) jσ js)
    (hψ : ψ' () = jc) (hζ : m.ι ζ = G₁.ι ζ')
    (hσ : ψ d₁.sigma = js) (hκ : ψ d₁.cusp = jc)
    (row : Fin count₀ → SheetRow bank u v G₁.L G₁.K)
    (hr : ∀ i, G₁.rows i = (row i).data)
    (hp : ∀ i, (row i).perm = perm (order i).2)
    (hpr : ∀ i, (row i).present = present (order i).2)
    (hfu : ∀ i, (row i).future = future (order i).2)
    (h₁ : ∀ i, (row i).C₁ = C₁ (order i).2) (h₂ : ∀ i, (row i).C₂ = C₂ (order i).2)
    (chart : ∀ i c, (leaf (order i).2 c).RayPrice (mark (order i).1) h₀ τ₀ (G₁.S js) (G₁.S jc)) :
    let moving := fun i c => (leaf (order i).2 c).formal (mark (order i).1) h₀
      (L₁ (order i).1) π u₁ (chart i c).lit
    (∀ i c, upU G₁.ι ((row i).point c) =
      ((leaf (order i).2 c).point ψ ψ' (moving i c)).gate js jc N₀ d₀ G₁.ι h) →
    (∀ i c, ∃ price : GrowthBudget G₁.K (G₁.e ∘ ψ), Stored G₁.ι price (moving i c) ∧
      ∀ j, price.h none ((τ₀).comp G₁.ι) j < G₁.S (ψ j)) →
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := η) (k₁ := k₁)
      paths frames levels h₀ leaf m (m₁) jσ jκ o₀ a' t' u v perm present future C₁ C₂
      π u₁ order mark p₁ L₁ (fun j => tint G₁.e G₁.S (endpoint).2 (ψ j)) := by
  intro moving he hprice
  obtain ⟨ρ, hρ, hrad⟩ := SampleDisc.radius G₁.e G₁.S H₀ L₀
  have ht (i) := G₁.sheet_points h js jc i (row i) (hr i)
    (fun c => (leaf (order i).2 c).point ψ ψ' (moving i c)) (he i)
  refine ⟨fun _ _ => ψ, ψ', js, jc, ζ', h, hm, hm', hc, hs, hψ, hζ, ρ, hρ, hrad,
    fun _ _ => hσ, fun _ _ => hκ, fun _ _ _ _ => rfl, chart,
    fun i => (row i).first, fun i => (row i).second, ⟨bank.anchor, bank.anchor.property⟩,
    fun i => ?_, fun i => (ht i).2, hprice⟩
  have hh := (ht i).1
  rw [hp, hpr, hfu, h₁, h₂] at hh
  exact hh

end BlockModel
end SectionConjecture.LogBound.TraceCharts
