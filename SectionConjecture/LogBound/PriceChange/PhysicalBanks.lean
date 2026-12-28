import SectionConjecture.LogBound.PriceChange.PhysicalWindow
import SectionConjecture.LogBound.PriceChange.BankHeat

/-!
# A common bank on the labels of the marked program

Trmean 190–222, Proof-PrescribedRows §§3–4. Fix all the actual
banks before making the choice of order or strike.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open scoped Classical

local instance physicalBanksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open ArchOutput PriceRows SignedSamples RowLaws InternalSheets

namespace Columns.Charts

open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)

local notation "B₀" => pairDesign fit F q hc K hz

/-- The two lists of raw units share the variables and field. The
permutations are determined by the physical charts. -/
structure Units (J L : Type) [Fintype J] [Field L] [NumberField L] where
  moving : (B₀).I → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ
  last : Bool → (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ

namespace Units

variable {v hS i} {J L : Type} [Fintype J] [Field L] [NumberField L]
    (a : Units v hS i J L)

/-- Issue the row at a prescribed window. -/
def row (pp : Fin P) := v.physicalWindow hS i pp a.moving a.last

/-- The auxiliary measurement removes both last gates. -/
def internal : Units v hS i J L := { a with last := fun _ => 1 }

theorem paid (pp : Fin P) {depth : J → ℕ+} (s : GrowthBudget L depth)
    (h : ∀ o, s.Carries (a.moving o)) (h' : ∀ o, s.Carries (a.last o)) :
    (a.row pp).Paid s :=
  ⟨h, h'⟩

end Units
end Columns.Charts

open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open MarkedCatalogue CostedLists ThermalPrice
open scoped Alphabet

variable {w : Regime} {k : ℝ} {d n o : ℕ} {z : UnitAddTorus (Fin d)}
    {g : Grouped w k d} [NeZero g.P] {p : ∀ i, Factors (g.v i)}
    {R : Type} {m m' : Menu} {q : ℕ} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {j : ∀ i, Columns (p i) z m m' R q}
    (v : ∀ i, (j i).Charts fit F hc K hz) {l : ℕ} (hs : 0 < signal k l)
    (e : Fin n ≃ Fin g.n) (i : ∀ a, (g.v a).ι)
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    {depth : J → ℕ+} (ι : L →+* qbar) (S : J → ℝ) (s : GrowthBudget L depth)
    (slot : J ↪ Fin o) (wind : J → ℕ+) (shift : J → Circle)

local notation "B₀" => pairDesign fit F q hc K hz
local notation "mark" => fun a => Prod.fst (labels g e a)
local notation "window" => fun a => Prod.snd (labels g e a)
local notation "sample" => fun a => i ((mark) a)
local notation "bank₀" => fun a => ScanReading.Compiled.bank (Columns.Charts.code (v ((mark) a)) hs) ((sample) a)

variable (u : ∀ a : Fin n, Columns.Charts.Units (v (labels g e a).1) hs
  (i (labels g e a).1) J L)

set_option maxHeartbeats 400000 in
/-- Bank the same arrays in the same order as `PassiveWindows.programs`.
The moving gates and the last units share a field and variable budget
across all observations. -/
def physicalBanks : Banks (B₀) n o where
  L := J
  K := L
  e := depth
  ι := ι
  S := S
  s := s
  slot := slot
  wind := wind
  shift := shift
  X a := (beltP g.P (g.v ((mark) a)).w.m ◇ (j ((mark) a)).register) ((sample) a)
  B := bank₀
  row := by
    intro a
    exact (u a).row ((window) a)

local notation "rows₀" => @physicalBanks w k d n o z g inferInstance p R m m' q
  t C ζ r fit F hc K hz j v l hs e i J L inferInstance inferInstance inferInstance
  depth ι S s slot wind shift u

set_option maxHeartbeats 400000 in
/-- The two temperatures suffice for all windows. Size is needed
only once per marking, before either order is selected. -/
theorem physical_fits {b : ℕ} {M D : ℝ} {E : Envelope} (hk : 2 ≤ k)
    (hn : 0 < n) (hd : ∀ a, 0 < S a)
    (hp : tick b * (5 * s.pit S) ≤ signal k l * E.F)
    (hl : ((B₀).pair.letters : ℝ) + 2 ≤ E.F)
    (hm : (B₀).pair.scoreBound + M ≤ E.F)
    (hT : ∀ a, (g.v a).F.W.eps (i a) ≤ tick b) (ht : t ≤ k * E.F)
    (hD : 8 * D + 2 ≤ E.F)
    (hX : ∀ a, BankSize k b l D ((beltP g.P (g.v a).w.m ◇ (j a).register) (i a)))
    (hU : ∀ a o, s.Carries ((u a).moving o)) (hH : ∀ a o, s.Carries ((u a).last o)) :
    (rows₀).Fits hk b l M E := by
  refine ⟨hn, hd, hp, hl, hm, ?_, ⟨D, hD, ?_⟩, ?_⟩
  · intro a
    exact (v ((mark) a)).heated (E := E) hs ((sample) a) hk b l (hT _)
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hl) ht
  · intro a
    exact hX ((mark) a)
  · intro a
    exact (u a).paid ((window) a) s (hU a) (hH a)


end
end SectionConjecture.LogBound.PriceChange
