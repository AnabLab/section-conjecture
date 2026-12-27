import SectionConjecture.LogBound.PriceChange.PhysicalLast
import SectionConjecture.LogBound.PriceChange.PhysicalWindow
import SectionConjecture.LogBound.PriceChange.TerminalRun
import SectionConjecture.LogBound.TorusLevels.WindowBank

/-!
# The two issued terminal actions on one H bank

Trmean 22–31 and 190–222. One physical panel gives all windows of the key.
The terminal action is indexed by its marking before repetition over the
windows. It has identity factors on the moving page, copies and belt.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups

namespace TerminalBudget

variable {I J K X : Type} [Fintype I] [Fintype J] [Field K] [NumberField K]
    [Fintype X] [DecidableEq X] {e : J → ℕ+} (u : I → Piece K e X)

/-- Pay a terminal schedule once, before repeating its units over the windows. -/
def lastBudget : GrowthBudget K e :=
  Finset.univ.sup fun a => (u a).cost

theorem lastBudget_carries (hu : ∀ a, (u a).cost.Carries (u a).unit) (a : I) :
    (lastBudget u).Carries (u a).unit :=
  (hu a).up (Finset.le_sup (f := fun i => (u i).cost) (Finset.mem_univ a))

/-- Regular schedules incur no pole charge. -/
theorem lastBudget_regular (hu : ∀ a, (u a).cost.Carries (u a).unit)
    (hm : ∀ a, (u a).cost.m = 0) (W : J → ℝ) : (lastBudget u).pit W = 0 :=
  (common (X := fun _ : I => X) (u := fun a => (u a).unit)
    (fun a => (u a).cost) hu hm).2 W

/-- One ramp on a common pair of axes, independent of the number of
positions, markings, and repetitions. -/
theorem lastBudget_ramp [DecidableEq J] (x y : J) {κ : ℝ} {N b j : ℕ}
    (cal : PriceBounds.SharedOrders κ N) (hk : 2 ≤ κ) (hb : cal.start ≤ b)
    (W : J → ℝ) (hW : 0 ≤ W)
    (hu : ∀ a, (u a).cost.Carries (u a).unit)
    (hm : ∀ a, (u a).cost.m ≤ axes e x y (1 + 3 * ScalarSteps.Calendar.width cal j b)) :
    tick b * (5 * (lastBudget u).pit W) ≤ signal κ j * (60 * (W x + W y) / κ ^ 9) := by
  have pit := (ramp_common (X := fun _ : I => X) (u := fun a => (u a).unit)
    (ScalarSteps.Calendar.width cal j b) x y (fun a => (u a).cost) hm hu).2
  exact ramp_cap x y cal hk hb hW (pit W hW)

end TerminalBudget

open OAI.Analysis.Harmonic
open Schanuel Presentation Circuit CAT Window PadicSchanuel.LocalWeights
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open ArchOutput PriceRows SignedSamples RowLaws InternalSheets TerminalBudget
open scoped Classical

local instance issuedPanelSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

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

/-- The bank is fixed for all labels, sheets and windows. The window
selects only the two cuts. -/
def issuedBank : HSlots.WindowBank (B₀) P where
  X := (beltP P c.w.m ◇ j.register) i
  bank := (v.code hS).bank i
  prep _ l a := physicalPrep (c := c) (B₀) v.D v.cf v.π i (v.leg hS i)
    (letter (l, some a))
  present pp := (v.leg hS i).symm ⁻¹' presentSet pp c.w.m j.register.toReg i
  future pp := (v.leg hS i).symm ⁻¹' futureSet pp c.w.m j.register.toReg i
  disjoint _ := Set.disjoint_left.mpr (fun _ hp hf => hf.2 hp)

local notation "bank₀" => v.issuedBank hS i

variable {J L : Type} [Fintype J] [Field L] [NumberField L]

/-- The complete placement, last actions and cuts agree with the physical
window for arbitrary choices of the moving units and terminal action. -/
theorem issuedBank_window (pp : Fin P)
    (g : (B₀).I → (Block (bank₀).bank.W.gen.portLayout J L)ˣ)
    (H : Bool → (Block (bank₀).bank.W.gen.portLayout J L)ˣ) :
    v.physicalWindow hS i pp g H =
      ⟨⟨g, (bank₀).prep pp⟩, H, (bank₀).present pp, (bank₀).future pp,
        (bank₀).disjoint pp⟩ := rfl

variable {I : Type} [Fintype I] {e : J → ℕ+} {h : ℕ}
    (u : I → Piece L e ((j.M ◇ c.Y.post) i)) (pick : Fin h → I)

/-- The arc field `LabelData.last`. The window map used by `issuedBank.frame`
can be different from the selection of terminal units. -/
def issuedLast (x : Fin h) : Bool → (Block (bank₀).bank.W.gen.portLayout J L)ˣ :=
  v.panelLast hS i (u (pick x)).unit

omit [Fintype I] in
/-- Payment works also for a terminal majorant split into ordinary and
pure time parts. Padding the raw unit preserves that exact majorant. -/
theorem issuedLast_paid {fare : GrowthBudget L e}
    (hu : ∀ a, fare.Carries (u a).unit) :
    ∀ x b, fare.Carries (v.issuedLast hS i u pick x b) :=
  fun x => v.panelLast_carries hS i _ (hu (pick x))

/-- The terminal hypothesis for `OperandCosts.fits_of_merged`. -/
theorem issuedLast_carries (hu : ∀ a, (u a).cost.Carries (u a).unit) :
    ∀ x b, (lastBudget u).Carries (v.issuedLast hS i u pick x b) :=
  v.issuedLast_paid hS i u pick (lastBudget_carries u hu)

omit [Fintype I] in
/-- The same unit, on the actual port of the ordered schedule. -/
theorem issuedLast_eval (x : Fin h) (p₀ : Port J L .arch) (G : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post)
    (hr : (u (pick x)).Reads p₀ (G.mat i)) :
    ∀ b : Bool, LastAt (W := c.F.W) (X := j.register) (k := i) (n := P * c.w.m i)
      p₀ (v.leg hS i) (if b then idG else (idG ⨷ G) ⨷ idG) (v.issuedLast hS i u pick x b) :=
  v.panelLast_eval hS i _ p₀ G hr.abs hr.eval.symm

end Columns.Charts
end
end SectionConjecture.LogBound.PriceChange
