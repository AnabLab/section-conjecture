import SectionConjecture.LogBound.TraceCharts.MarkedObservation
import SectionConjecture.LogBound.TraceCharts.LetterPrice
import SectionConjecture.LogBound.OperandSheets.LetterPrice
import SectionConjecture.LogBound.TorusLevels.HSlots

/-!
# The observation on the prepared H program

Trmean 190–250 and 316–323, trchoice 407–425. Use the issued ordering of
the lifts and windows. The sheet template depends on the window and address,
while the formal markings and prices depend on the lift as well. The same
argument applies to the two gate orders and to either expansion.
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

variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

open OperandLetters OperandSheets PlacementMean CostedLists MarkedCatalogue

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable [Fintype Λ₀] [Fintype J]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X : Type} [Fintype X] {bank : Scored.Bank X}
  {D₁ : Design}
  (leaf : Fin w₀ → D₁.I → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  (prep : Fin w₀ → D₁.I ⊕ D₁.J → Slot D₁.q × List Bool → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg)
  (disj : ∀ w, Disjoint (present w) (future w))
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ M₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) ((units hk b₁ j₁).R * q₁)
    (c₁.ordinary + c₁.privateDim))
  (A₁₀ W₁ : ℝ) (hq : |q₁| ≤ M₁) [NeZero N₀] [NeZero d₀] {ζ : m.K}
  (jσ jκ : m.L) {g : ℕ} {s₀ : Slots c₁ g} (o₀ : s₀.Outer b₁)
  (a' : ι₁) (t' : UnitAddTorus (Fin g))

local notation "obs₂" => s₀.recover b₁ (o₀, a', t')

variable {k₁ A₁ X₁ I₂ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)

variable {μ : Type} (order : Fin (R.sheetCount paths frames levels w₀) ≃ μ × Fin w₀)
  (mark : μ → (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (p₁ : μ → A₁ →+* qbar)
  (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
  (x : HExpansion (HFrame.uniform (D := D₁) bank (fun i => (order i).2)
    prep present future disj) (c₁.ordinary + c₁.privateDim) N₀ d₀)
  (last : Fin (R.sheetCount paths frames levels w₀) →
    Bool → (Block bank.W.gen.portLayout x.L x.K)ˣ)
  {env : Envelope}
  (fit : (x.banks last).Fits hk b₁ j₁ M₁ env) (dir : Bool)
  (ψ : Z ↪ x.L) (ψ' : Unit ↪ x.L)

local notation "m₁" => GateBlock.marked (GateBlock.AtPrice.block (fit.price dir)) A₁₀ W₁ hq
local notation "endpoint" => palette (m₁) obs₂
local notation "τ₀" => (endpoint).1.1
local notation "sig" => signal κ j₁
local notation "index₀" i => Prod.fst (order i)
local notation "prepared" => (fun w (c : Address D₁.I D₁.q) =>
  SheetLeaf.prepare (leaf w (Prod.fst c)) (prep w (Sum.inl (Prod.fst c)) (Prod.snd c)))

set_option maxHeartbeats 400000 in
/-- The two individual gate estimates and the identification of the
unprepared letter give the observation of the full issued block. -/
theorem at_prepared
    (hm : jσ ≠ jκ) (hm' : x.js ≠ x.jc)
    (hc : SharedSlot s₀ m (m₁) jκ x.jc) (hs : SharedSlot s₀ m (m₁) jσ x.js)
    (hψ : ψ' () = x.jc) (hζ : m.ι ζ = x.ι x.ζ)
    (hσ : ψ d₁.sigma = x.js) (hκ : ψ d₁.cusp = x.jc)
    (hseed : ∀ w c, ∃ s : GrowthBudget x.K (x.e ∘ ψ'), Stored x.ι s (leaf w c).seed)
    (price : ∀ i c, (leaf (order i).2 c).PricedAt (mark (index₀ i)) h₀ (L₁ (index₀ i)) π u₁
      x.ι (x.e ∘ ψ) (x.S ∘ ψ) τ₀)
    (letters : ∀ i c (y :
      (leaf (order i).2 c).RayPrice (mark (index₀ i)) h₀ τ₀ (x.S x.js) (x.S x.jc)),
      (x.leaf i c).leaf = (leaf (order i).2 c).point ψ ψ'
        ((leaf (order i).2 c).formal (mark (index₀ i)) h₀ (L₁ (index₀ i)) π u₁ y.lit)) :
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := η) (k₁ := k₁)
      paths frames levels h₀ prepared m (m₁) jσ jκ o₀ a' t'
      (D₁.pair.term sig dir) (D₁.pair.term sig (!dir))
      (fun w r => prep w (.inr r.1) r.2) present future
      (fun _ => D₁.pair.radius sig dir) (fun _ => D₁.pair.radius sig (!dir))
      π u₁ order mark p₁ L₁ (fun j => tint x.e x.S (endpoint).2 (ψ j)) := by
  have paid (i) (c : D₁.I) :
      ∃ y : (leaf (order i).2 c).RayPrice (mark (index₀ i)) h₀ τ₀ (x.S x.js) (x.S x.jc),
      ∃ s : GrowthBudget x.K (x.e ∘ ψ),
        Stored x.ι s ((leaf (order i).2 c).formal (mark (index₀ i)) h₀
          (L₁ (index₀ i)) π u₁ y.lit) ∧
        ∀ j, s.h none ((τ₀).comp x.ι) j < x.S (ψ j) := by
    rw [← hσ, ← hκ]
    exact price i c
  choose chart s hstored hsmall using paid
  let point (i) (c : D₁.I) := (leaf (order i).2 c).point ψ ψ'
    ((leaf (order i).2 c).formal (mark (index₀ i)) h₀ (L₁ (index₀ i)) π u₁ (chart i c).lit)
  let row := fun i => ((x.banks last).row i).sheet sig dir
  refine R.at_marked paths frames levels h₀ prepared m (fit.price dir).block A₁₀ W₁ hq
    jσ jκ o₀ a' t' _ _ _ _ _ _ _ π u₁ order mark p₁ L₁ ψ ψ' x.js x.jc x.hζ
    hm hm' hc hs hψ hζ hσ hκ row (fit.price_rows dir)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i c => (leaf (order i).2 c.1).preparePrice (mark (index₀ i)) h₀
      (prep (order i).2 (.inl c.1) c.2) (chart i c.1)) ?_ ?_
  · intro i c
    refine ((x.banks last).row i).upU_sheet_point (fit.paid i) (point i)
      (js := x.js) (jc := x.jc) (h := x.hζ) (ι := x.ι) ?_
      (fun l => ⟨s i l, hstored i l⟩) (hseed (order i).2) sig dir c
    intro l
    exact (x.banks_motion last i l).trans
      (congrArg (PointLeaf.point x.js x.jc N₀ d₀ x.ι x.hζ) (letters i l (chart i l)))
  · exact fun i c => ⟨s i c.1, hstored i c.1, hsmall i c.1⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
