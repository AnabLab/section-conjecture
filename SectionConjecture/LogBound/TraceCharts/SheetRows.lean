import SectionConjecture.LogBound.TraceCharts.AssignedRebased

/-!
# Arithmetic rows of one physical list

Trmean 190–268. Keep the formal gates on the original lift, with the
full row order and prices. The same row identity gives the mesh bounds
of the reference sheet and the assignment at a physical endpoint.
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

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m' : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) q₁
    (c₁.ordinary + c₁.privateDim))
  [NeZero d₀] [NeZero N₀]

variable (u v : Term (Atom I₁ J₁))
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)

local notation "count₀" => R.sheetCount paths frames levels w₀

variable {k₁ A₁ X₁ I₂ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)

set_option maxHeartbeats 400000 in
/-- Both the stored point gates and the strict prices on the
moving series refer to the original arithmetic ordering. -/
def SheetRows {μ : Type} (order : Fin count₀ ≃ μ × Fin w₀)
    (mark : μ → Towers →+* qbar) (p₁ : μ → A₁ →+* qbar)
    (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
    (τ : qbar →+* ℂ) (φ : Fin w₀ → I₁ → Z ↪ m'.L) (φ' : Unit ↪ m'.L)
    (js jc : m'.L) {ζ' : m'.K} (h : IsPrimitiveRoot ζ' d₀)
    (chart : ∀ i c, (leaf (order i).2 c).RayPrice (mark (order i).1) h₀ τ (m'.S js) (m'.S jc))
    (first second : Fin count₀ → (Block bank.W.gen.portLayout m'.L m'.K)ˣ)
    (hY : bank.sites.Nonempty) : Prop :=
  let idx := fun i => (order i).2
  let moving := fun i c => (leaf (idx i) c).formal (mark (order i).1) h₀
    (L₁ (order i).1) π u₁ (chart i c).lit
  (∀ i, m'.rows i =
    (SheetRow.ofLeaves (B := bank) js jc N₀ d₀ m'.ι h u v
      (fun c => (leaf (idx i) c).point (φ (idx i) c) φ' (moving i c))
      (perm (idx i)) (first i) (second i) (present (idx i)) (future (idx i)) hY
      (C₁ (idx i)) (C₂ (idx i))).data) ∧
  (∀ i c, Stored m'.ι m'.s
    (((leaf (idx i) c).point (φ (idx i) c) φ' (moving i c)).gate js jc N₀ d₀ m'.ι h)) ∧
  ∀ i c, ∃ price : GrowthBudget m'.K (m'.e ∘ φ (idx i) c),
    Stored m'.ι price (moving i c) ∧
    ∀ j, price.h none (τ.comp m'.ι) j < m'.S (φ (idx i) c j)

set_option maxHeartbeats 400000 in
omit [FiniteDimensional K L] [DecidableEq X] [Algebra.Etale (MvPolynomial X₁ k₁) A₁] in
/-- Recover the two fills and the row identities for the gate block
whose marked rows are used in the reference evaluation. -/
theorem SheetRows.windows {μ : Type} (order : Fin count₀ ≃ μ × Fin w₀)
    (mark : μ → Towers →+* qbar) (p₁ : μ → A₁ →+* qbar)
    (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
    (τ : qbar →+* ℂ) (φ : Fin w₀ → I₁ → Z ↪ m'.L) (φ' : Unit ↪ m'.L)
    (js jc : m'.L) {ζ' : m'.K} (h : IsPrimitiveRoot ζ' d₀)
    (chart : ∀ i c, (leaf (order i).2 c).RayPrice (mark (order i).1) h₀ τ (m'.S js) (m'.S jc))
    (first second : Fin count₀ → (Block bank.W.gen.portLayout m'.L m'.K)ˣ)
    (hY : bank.sites.Nonempty)
    (rows : R.SheetRows (c₁ := c₁) paths frames levels h₀ leaf m' u v perm present future C₁ C₂
      π u₁ order mark p₁ L₁ τ φ φ' js jc h chart first second hY) :
    ∃ row : Fin count₀ → SheetRow bank u v m'.L m'.K,
      (∀ i, m'.rows i = (row i).data) ∧
      (∀ i, (row i).C₁ = C₁ (order i).2) ∧ ∀ i, (row i).C₂ = C₂ (order i).2 := by
  let idx := fun i => (order i).2
  let moving := fun i c => (leaf (idx i) c).formal (mark (order i).1) h₀
    (L₁ (order i).1) π u₁ (chart i c).lit
  refine ⟨fun i => SheetRow.ofLeaves (B := bank) js jc N₀ d₀ m'.ι h u v
    (fun c => (leaf (idx i) c).point (φ (idx i) c) φ' (moving i c))
    (perm (idx i)) (first i) (second i) (present (idx i)) (future (idx i)) hY
    (C₁ (idx i)) (C₂ (idx i)), ?_, fun _ => rfl, fun _ => rfl⟩
  exact rows.1

end BlockModel
end SectionConjecture.LogBound.TraceCharts
