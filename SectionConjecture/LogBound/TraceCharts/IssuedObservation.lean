import SectionConjecture.LogBound.TraceCharts.MovingLeaf
import SectionConjecture.LogBound.TraceCharts.PreparedObservation

/-!
# Observation of a bank of H letters from the sheet

Trmean 190–205 and 217–250. Fix the atoms, seeds and ports by window and
letter, then issue the letters in the order of the lifts. The seed and the
preparations stay fixed. The budget of a moving gate may use the observed
embedding, independently of the proof used to issue its markings.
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

/-- One letter of a fixed window before the choices of lift and expansion. -/
structure WindowLetter {b₀ : ℕ} (h₀ : 1 ≤ b₀) (N₀ d₀ : ℕ) (Port : Type) where
  atom : R.MovingAtom paths frames levels b₀
  seed : MovingLeaf.Seed (R.marked (frames atom.i) h₀ atom.hi atom.v)
    (R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames atom.i) b₀))
  rest : Type
  [finite : Fintype rest]
  [dec : DecidableEq rest]
  eM : Pump.Hub N₀ d₀ (atom.Port × seed.PortSet) × rest ≃ Port
  perm : Equiv.Perm Port

attribute [instance] WindowLetter.finite WindowLetter.dec

variable {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀) {X : Type} [Fintype X]
  {bank : Scored.Bank X} {D₁ : Design}
  (t : Fin w₀ → D₁.I → R.WindowLetter paths frames levels h₀ N₀ d₀ bank.Leg)

namespace WindowLetter

variable {R paths frames levels h₀} {Port : Type}
  (a : R.WindowLetter paths frames levels h₀ N₀ d₀ Port)

/-- The physical template to use on the common covering graph. -/
abbrev sheet : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port :=
  SheetLeaf.ofSeed a.atom a.seed a.rest a.eM a.perm

end WindowLetter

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

/-- The issued letter uses the window at the second index and the lift at the first. -/
def issuedLetters (i : Fin (R.sheetCount paths frames levels w₀)) (c : D₁.I) :
    MovingLeaf N₀ d₀ Hs.L bank.Leg :=
  let a := t (order i).2 c
  MovingLeaf.ofSheet a.atom h₀ a.seed a.rest a.eM a.perm (mark (order i).1)
    (L₁ (order i).1) π u₁ (lit i c) ψ ψ'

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

/-- A single application for both lists. For the arc use the full sum of
the error and shared coordinates, and for the internal list just the shared ones. -/
theorem at_issued (fit : ((program).banks last).Fits hk b₁ j₁ M₁ env) (dir : Bool)
    (hm : jσ ≠ jκ) (hm' : Hs.js ≠ Hs.jc)
    (hc : SharedSlot s₀ m ((fit.price dir).block.marked A₁₀ W₁ hq) jκ Hs.jc)
    (hs : SharedSlot s₀ m ((fit.price dir).block.marked A₁₀ W₁ hq) jσ Hs.js)
    (hψ : ψ' () = Hs.jc) (hζ : m.ι ζ = Hs.ι Hs.ζ)
    (hσ : ψ d₁.sigma = Hs.js) (hκ : ψ d₁.cusp = Hs.jc)
    (hseed : ∀ w c, ∃ s : GrowthBudget Hs.K (Hs.e ∘ ψ'), Stored Hs.ι s (t w c).seed.series)
    (price : ∀ i c, (t (order i).2 c).sheet.PricedAt (mark (order i).1) h₀ (L₁ (order i).1)
      π u₁ Hs.ι (Hs.e ∘ ψ) (Hs.S ∘ ψ) o₀.1.1) :
    let endpoint := (fit.price dir).block.marked A₁₀ W₁ hq
    let sig := signal κ j₁
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := η) (k₁ := k₁)
      paths frames levels h₀ prepared m endpoint jσ jκ o₀ a' t'
      (D₁.pair.term sig dir) (D₁.pair.term sig (!dir))
      (fun w r => prep w (.inr r.1) r.2) present future
      (fun _ => D₁.pair.radius sig dir) (fun _ => D₁.pair.radius sig (!dir))
      π u₁ order mark p₁ L₁ (fun j => tint Hs.e Hs.S (palette endpoint obs₂).2 (ψ j)) := by
  refine R.at_prepared paths frames levels h₀ (fun w c => (t w c).sheet)
    prep present future disj m A₁₀ W₁ hq jσ jκ o₀ a' t' π u₁ order mark p₁ L₁
    program last fit dir ψ ψ' hm hm' hc hs hψ hζ hσ hκ hseed price ?_
  intro i c y
  let a := t (order i).2 c
  exact MovingLeaf.ofSheet_leaf a.atom h₀ a.seed a.rest a.eM a.perm (mark (order i).1)
    (L₁ (order i).1) π u₁ (lit i c) ψ ψ' y.lit

end BlockModel
end SectionConjecture.LogBound.TraceCharts

namespace SectionConjecture.LogBound.OperandSheets.HSlots.ArcAxes

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean OperandLetters SignedSamples InternalSheets PriceRows CostedLists MarkedCatalogue

variable {o d : ℕ} {Hs : HSlots o d} {Λ : Type} [Fintype Λ] (Ax : Hs.ArcAxes Λ)

/-- All coordinates of the lead list, including the extra time and error axes. -/
def full : HSlots o d where
  L := Option Λ ⊕ Hs.L
  K := Hs.K
  e := Sum.elim Ax.e Hs.e
  ι := Hs.ι
  S := Sum.elim Ax.S Hs.S
  slot := ⟨Sum.elim Ax.slot Hs.slot, Ax.inj⟩
  wind := Sum.elim Ax.wind Hs.wind
  shift := Sum.elim Ax.shift Hs.shift
  js := .inr Hs.js
  jc := .inr Hs.jc
  ζ := Hs.ζ
  hζ := Hs.hζ

/-- The observation for the full coordinates is literally the arc program. -/
theorem full_common {D : Design} {n h : ℕ} {F : HFrame D h}
    (s : GrowthBudget Hs.K (Sum.elim Ax.e Hs.e))
    (leaf : ∀ i, D.I → MovingLeaf n d (Option Λ ⊕ Hs.L) (F.B i).W.gen.portLayout.port) :
    Ax.full.common (F := F) s leaf = HSlots.arc (F := F) Ax s leaf := rfl

end SectionConjecture.LogBound.OperandSheets.HSlots.ArcAxes
