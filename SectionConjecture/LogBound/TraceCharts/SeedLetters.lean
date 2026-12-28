import SectionConjecture.LogBound.TraceCharts.SeedAtoms
import SectionConjecture.LogBound.TraceCharts.WindowSeed

/-!
# The letters of a fixed window on the joint graph of the seeds

Trchoice 34–60 and trmean 190–250. This is the per-seed form of
`WindowLetter`, `issuedLetters` and `WindowLetter.cusp_order`. A letter
carries one moving atom, which uses
one seed, and a stationary Tate seed on the marked chart of that seed
at the reference centre of the atom. All charts use the root order
`e₀`, so the cusp order test of a letter compares the cusp slot with
`e₀` itself, for every seed and every level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux TateSeeds OperandSheets
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

/-- One letter of a fixed window before the choices of lift and expansion. -/
structure WindowLetter {b₀ : ℕ} (h₀ : 1 ≤ b₀) (N₀ d₀ : ℕ) (Port : Type) where
  /-- The moving atom, on one seed. -/
  atom : a.MovingAtom F levels b₀
  /-- The stationary seed at the reference centre of the atom. -/
  seed : MovingLeaf.Seed ((a.line atom.i).seedMarked (he₀ atom.i) h₀ atom.hi atom.v)
    ((a.line atom.i).seedCoords (F atom.i) b₀)
  /-- Spectator registers. -/
  rest : Type
  [finite : Fintype rest]
  [dec : DecidableEq rest]
  /-- The identification with the physical ports. -/
  eM : Pump.Hub N₀ d₀ (atom.Port × seed.PortSet) × rest ≃ Port
  /-- The permutation on the physical ports. -/
  perm : Equiv.Perm Port

attribute [instance] WindowLetter.finite WindowLetter.dec

namespace WindowLetter

variable {a F levels e₀ he₀} {b₀ N₀ d₀ : ℕ} {h₀ : 1 ≤ b₀} {Port : Type}
  (a₀ : a.WindowLetter F levels e₀ he₀ h₀ N₀ d₀ Port)

/-- The physical template to use on the common covering graph. -/
abbrev sheet : a.SheetLeaf F levels b₀ N₀ d₀ Port :=
  SheetLeaf.ofSeed a₀.atom a₀.seed a₀.rest a₀.eM a₀.perm

set_option quotPrecheck false in
local notation "M₀" => (a.line a₀.atom.i).seedMarked (he₀ a₀.atom.i) h₀ a₀.atom.hi a₀.atom.v

/-- The cusp order test is the root order of the chart at the actual
reference centre of this letter, which is `e₀` for every seed. -/
theorem cusp_order {o d : ℕ} (Hs : HSlots o d) (hκ : (Hs.e Hs.jc).val = e₀.val) :
    Hs.e Hs.jc = (M₀).e :=
  Subtype.ext hκ

end WindowLetter

open Arith LocalSplitting Specialize EndpointBase Receiver OperandLetters

variable [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀) {X : Type} [Fintype X]
  {bank : Scored.Bank X} {D₁ : Design}
  (t : Fin w₀ → D₁.I → a.WindowLetter F levels e₀ he₀ h₀ N₀ d₀ bank.Leg)
  {c₁ : RowLaws.Parameters}
  {k₁ A₁ X₁ I₂ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)
  {Row μ : Type} (order : Row ≃ μ × Fin w₀)
  (mark : μ → AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (p₁ : μ → A₁ →+* qbar)
  (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
  (Hs : HSlots (c₁.ordinary + c₁.privateDim) d₀)
  (ψ : Z ↪ Hs.L) (ψ' : Unit ↪ Hs.L)
  {ink : ∀ i : Row, ∀ c : D₁.I,
    Ink ((a.line (t (order i).2 c).atom.i).seedCoords (F (t (order i).2 c).atom.i) b₀).Var}
  (lit : ∀ i c, (t (order i).2 c).sheet.LitAt e₀ he₀ (mark (order i).1) h₀ (ink i c))

/-- The issued letter uses the window at the second index and the lift at
the first. The rows may be indexed by any type with the given order; on
the joint graph they are the positions `Fin (AtOrder.sheetCount …)`. -/
def issuedLetters (i : Row) (c : D₁.I) : MovingLeaf N₀ d₀ Hs.L bank.Leg :=
  let a₀ := t (order i).2 c
  a.letter F levels e₀ he₀ a₀.atom h₀ a₀.seed a₀.rest a₀.eM a₀.perm (mark (order i).1)
    (L₁ (order i).1) π u₁ (lit i c) ψ ψ'

end SeedLines
end SectionConjecture.LogBound.TraceCharts
