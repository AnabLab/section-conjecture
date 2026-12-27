import SectionConjecture.LogBound.TraceCharts.IssuedObservation
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks

/-!
# The issued observation on the score grid

Trchoice 407–425 and trmean 217–250. The forward order starts with the
false operand. Alignment changes its terms and fills, preserving the
prepared points, the two slots and the price of every moving letter.
The strike enters only when marking the block.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open scoped Classical

variable {D : Design} {L K X : Type} [Fintype L] [Field K] [NumberField K]
  [Fintype X] {B : Scored.Bank X}

/-- The operands, last gates and fills in the order used by
`GateBlock.AtPrice.compile` on the registered pair. -/
def Window.gridSheet (W : Window D B L K) (p : ℕ) (δ R : ℝ) (dir : Bool) :
    SheetRow B (alignTerm p δ (D.pair.term R (!dir))) (alignTerm p δ (D.pair.term R dir))
      L K where
  point := W.placement.point
  perm := W.placement.ref
  first := W.last (!dir)
  second := W.last dir
  present := W.present
  future := W.future
  hY := ⟨B.anchor, B.anchor.property⟩
  C₁ := align p δ (D.pair.radius R (!dir))
  C₂ := align p δ (D.pair.radius R dir)

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {h o b j : ℕ} {A : Banks D h o} {κ M δ : ℝ} {hk : 2 ≤ κ} {E : Envelope}

/-- The raw row identity for both the reference bound and the ordered lists. -/
theorem Banks.Fits.grid_rows (fit : A.Fits hk b j (M + δ / (units hk b j).R) E)
    (p : ℕ) [Fact p.Prime] (hδ : 0 < δ) (dir : Bool) (i : Fin h) :
    (GateBlock.AtPrice.compile (M := M) p hδ (fit.price false) dir).gates.rows i =
      ((A.row i).gridSheet p δ (signal κ j) dir).data := by
  cases dir <;> rfl

end SectionConjecture.LogBound.OperandSheets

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

variable {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀) {X : Type} [Fintype X]
  {bank : Scored.Bank X} {D₁ : Design}
  (t : Fin w₀ → D₁.I → R.WindowLetter paths frames levels h₀ N₀ d₀ bank.Leg)

variable [Fintype Λ₀] [Fintype J]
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
  (Hs : HSlots (c₁.ordinary + c₁.privateDim) d₀)
  (ψ : Z ↪ Hs.L) (ψ' : Unit ↪ Hs.L)
  {ink : ∀ i : Fin (R.sheetCount paths frames levels w₀), ∀ c : D₁.I,
    Ink (R.M.D.coords R.M.line R.M.cusp
      ((frames (t (order i).2 c).atom.i).level b₀)).Var}
  (lit : ∀ i c, (t (order i).2 c).sheet.LitAt (mark (order i).1) h₀ (ink i c))

variable (s₁ : GrowthBudget Hs.K Hs.e)
  (last : Fin (R.sheetCount paths frames levels w₀) →
    Bool → (Block bank.W.gen.portLayout Hs.L Hs.K)ˣ)
  {env : Envelope}

local notation "issue" => R.issuedLetters paths frames levels h₀ (bank := bank) (D₁ := D₁) (c₁ := c₁)
  t π u₁ order mark p₁ L₁ Hs ψ ψ' lit
local notation "frm" => HFrame.uniform (D := D₁) bank (fun i => Prod.snd (order i))
  prep present future disj
local notation "program" => Hs.common (F := frm) s₁ issue
local notation "prepared" => (fun w (c : Address D₁.I D₁.q) =>
  SheetLeaf.prepare (WindowLetter.sheet (t w (Prod.fst c)))
    (prep w (Sum.inl (Prod.fst c)) (Prod.snd c)))

variable {δ : ℝ} (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ)

local notation "gate₀" fit:max dir:max => GateBlock.AtPrice.gates
  (GateBlock.AtPrice.compile (M := M₁) p₀ hδ (Banks.Fits.price fit false) dir)
local notation "rows₀" fit:max dir:max => GateBlock.marked (gate₀ fit dir) A₁₀ W₁ hq

set_option maxHeartbeats 400000 in
/-- Read the aligned block in its actual order. Take `Hs` to be the common slots
for the internal list and `Ax.full` for the lead list. -/
theorem at_grid
    (fit : ((program).banks last).Fits hk b₁ j₁ (M₁ + δ / (units hk b₁ j₁).R) env)
    (dir : Bool) (hm : jσ ≠ jκ) (hm' : Hs.js ≠ Hs.jc)
    (hc : SharedSlot s₀ m (rows₀ fit dir) jκ Hs.jc) (hs : SharedSlot s₀ m (rows₀ fit dir) jσ Hs.js)
    (hψ : ψ' () = Hs.jc) (hζ : m.ι ζ = Hs.ι Hs.ζ)
    (hσ : ψ d₁.sigma = Hs.js) (hκ : ψ d₁.cusp = Hs.jc)
    (hseed : ∀ w c, ∃ s : GrowthBudget Hs.K (Hs.e ∘ ψ'), Stored Hs.ι s (t w c).seed.series)
    (price : ∀ i c, (t (order i).2 c).sheet.PricedAt (mark (order i).1) h₀ (L₁ (order i).1)
      π u₁ Hs.ι (Hs.e ∘ ψ) (Hs.S ∘ ψ) o₀.1.1) :
    let sig := signal κ j₁
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := η) (k₁ := k₁)
      paths frames levels h₀ prepared m (rows₀ fit dir) jσ jκ o₀ a' t'
      (alignTerm p₀ δ (D₁.pair.term sig (!dir))) (alignTerm p₀ δ (D₁.pair.term sig dir))
      (fun w r => prep w (.inr r.1) r.2) present future
      (fun _ => align p₀ δ (D₁.pair.radius sig (!dir)))
      (fun _ => align p₀ δ (D₁.pair.radius sig dir))
      π u₁ order mark p₁ L₁ (fun j => tint Hs.e Hs.S (palette (rows₀ fit dir) obs₂).2 (ψ j)) := by
  intro sig
  have paid (i) (c : D₁.I) :
      ∃ y : (t (order i).2 c).sheet.RayPrice (mark (order i).1) h₀ o₀.1.1 (Hs.S Hs.js) (Hs.S Hs.jc),
      ∃ s : GrowthBudget Hs.K (Hs.e ∘ ψ),
        Stored Hs.ι s ((t (order i).2 c).sheet.formal (mark (order i).1) h₀
          (L₁ (order i).1) π u₁ y.lit) ∧
        ∀ j, s.h none (o₀.1.1.comp Hs.ι) j < Hs.S (ψ j) := by
    rw [← hσ, ← hκ]
    exact price i c
  choose chart budget stored slope using paid
  let row := fun i => (((program).banks last).row i).gridSheet p₀ δ sig dir
  refine R.at_marked paths frames levels h₀ prepared m (gate₀ fit dir) A₁₀ W₁ hq
    jσ jκ o₀ a' t' _ _ _ _ _ _ _ π u₁ order mark p₁ L₁ ψ ψ' Hs.js Hs.jc Hs.hζ
    hm hm' hc hs hψ hζ hσ hκ row (fit.grid_rows p₀ hδ dir)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i c => (t (order i).2 c.1).sheet.preparePrice (mark (order i).1) h₀
      (prep (order i).2 (.inl c.1) c.2) (chart i c.1)) ?_
    (fun i c => ⟨budget i c.1, stored i c.1, slope i c.1⟩)
  intro i c
  exact (((program).banks last).row i).upU_sheet_point (fit.paid i)
    (fun l => ((issue) i l).leaf) (js := Hs.js) (jc := Hs.jc) (h := Hs.hζ) (ι := Hs.ι)
    ((program).banks_motion last i) (fun l => ⟨budget i l, stored i l⟩)
    (hseed (order i).2) sig (!dir) c

end BlockModel
end SectionConjecture.LogBound.TraceCharts
