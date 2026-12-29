import SectionConjecture.LogBound.PriceChange.FixedBank
import SectionConjecture.LogBound.PriceChange.FixedPlacement
import SectionConjecture.LogBound.PriceChange.PhysicalWindow

/-!
# The preassigned arithmetic window

Trwindow 209–221 and trmean 53–88. Use the arithmetic leg to read
both cuts and all preparation permutations. The same port layout
carries the moving units and the two terminal units to the physical
window. The belt is unchanged by amplification.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Schanuel Presentation Circuit Window
open FullRows OperandLetters OperandSheets PlacementMean
open scoped Classical

namespace FixedPorts

/-- The four fields of a marked window that depend on its index in
`OperandSheets.Banks`. -/
abbrev Packed (B : Design) (J E : Type) [Fintype J] [Field E] [NumberField E] :=
  Σ A : Type, Σ f : Fintype A, letI := f; Σ b : Scored.Bank A, OperandSheets.Window B b J E

/-- Keep the bank and its window together when the row type changes. -/
def pack {B : Design} {J E : Type} [Fintype J] [Field E] [NumberField E]
    {A : Type} [Fintype A] {b : Scored.Bank A}
    (v : OperandSheets.Window B b J E) : Packed B J E :=
  ⟨A, inferInstance, b, v⟩

variable {J E : Type} [Fintype J] [Field E] [NumberField E]
    {ι : Type} (X : Reg ι) (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (B : Design) (D : ∀ l, Fin (B.g l) → Reg ι)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (i : ι) (pp : Fin P)

/-- Read the cuts on the belt in the given numbering. The same
numbering conjugates the preparations. -/
def windowOn {A : Type} [Fintype A] (b : Scored.Bank A)
    (r : row X P m B.q i ≃ b.Leg)
    (u : B.I → (Block b.W.gen.portLayout J E)ˣ)
    (H : Bool → (Block b.W.gen.portLayout J E)ˣ) : OperandSheets.Window B b J E where
  placement := ⟨u, fun l a => prep X P m B D cf π i r (letter (l, some a))⟩
  last := H
  present := r.symm ⁻¹' presentSet pp m (X.prod (pad X B.q)) i
  future := r.symm ⁻¹' futureSet pp m (X.prod (pad X B.q)) i
  disjoint := Set.disjoint_left.mpr (fun _ hp hf => hf.2 hp)

/-- The arithmetic window fixed before choosing the sample. -/
def window (t ε : ℝ)
    (u : B.I → (Block (bank X P m t ε B.q i).W.gen.portLayout J E)ˣ)
    (H : Bool → (Block (bank X P m t ε B.q i).W.gen.portLayout J E)ˣ) :
    OperandSheets.Window B (bank X P m t ε B.q i) J E :=
  windowOn X P m B D cf π i pp (bank X P m t ε B.q i) (leg X P m t ε B.q i) u H

theorem pack_transport {a b : Ordered i (row X P m B.q i)} (h : a = b)
    (e : (Block a.2.1.W.gen.portLayout J E)ˣ = (Block b.2.1.W.gen.portLayout J E)ˣ)
    (u : B.I → (Block b.2.1.W.gen.portLayout J E)ˣ)
    (H : Bool → (Block b.2.1.W.gen.portLayout J E)ˣ) :
    pack (windowOn X P m B D cf π i pp a.2.1 (a.2.2.1.trans a.2.2.2)
      (fun l => cast e.symm (u l)) (fun s => cast e.symm (H s))) =
    pack (windowOn X P m B D cf π i pp b.2.1 (b.2.2.1.trans b.2.2.2) u H) := by
  subst b
  rfl

end FixedPorts

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance fixedWindowSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}

namespace Columns

variable (j : Columns p z m m' R q)
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

variable {S : ℝ} (hS : 0 < S) (i : c.ι)

local notation "B₀" => pairDesign fit F q hc K hz

namespace Charts

variable {j fit F hc K hz} (v : Charts j fit F hc K hz)
    {ε : ℝ} (hε : c.F.W.eps i = ε)

include hε in
/-- The equality used to carry arithmetic units onto any compiled chart. -/
theorem fixed_blocks (J E : Type) [Field E] :
    (Block ((v.code hS).bank i).W.gen.portLayout J E)ˣ =
      (Block (FixedPorts.bank j.X.toReg P c.w.m t ε q i).W.gen.portLayout J E)ˣ :=
  FixedPorts.physical_blocks (c := c) (B₀) j.motion v.agree v.system v.warm
    v.D v.cf v.π t hS i hε J E

variable {J E : Type} [Fintype J] [Field E] [NumberField E]
    (pp : Fin P)
    (u : (pairDesign fit F q hc K hz).I →
      (Block (FixedPorts.bank j.X.toReg P c.w.m t ε q i).W.gen.portLayout J E)ˣ)
    (H : Bool → (Block (FixedPorts.bank j.X.toReg P c.w.m t ε q i).W.gen.portLayout J E)ˣ)

local notation "eq₀" => Charts.fixed_blocks hS i v hε J E

set_option maxHeartbeats 400000 in
/-- The full physical window of a fixed chart agrees with the window
assigned on the arithmetic bank, including its two belt cuts and
both orders of the last gates. -/
theorem fixed_window :
    FixedPorts.pack (v.physicalWindow hS i pp
      (fun l => cast (eq₀).symm (u l)) (fun s => cast (eq₀).symm (H s))) =
    FixedPorts.pack (FixedPorts.window j.X.toReg P c.w.m (B₀)
      (fun l j => (v.D l j).toReg) v.cf
      v.π i pp t ε u H) := by
  let V := fun l => cast (eq₀).symm (u l)
  have hp' : v.placement hS i V =
      ⟨V, fun l a => FixedPorts.prep j.X.toReg P c.w.m (B₀) (fun l j => (v.D l j).toReg)
        v.cf v.π i
        ((FixedPorts.thermalOrder j.X.toReg P c.w.m c.F.W.thermalScale q i).trans
          (v.leg hS i)) (letter (l, some a))⟩ := by
    exact congrArg (fun Q =>
      (⟨V, Q⟩ : Placement (B₀) ((v.code hS).bank i).W.gen.portLayout J E))
      (funext fun l => funext fun a =>
        FixedPorts.physicalPrep_transport (c := c) j.X.toReg (B₀)
          (fun l j => (v.D l j).toReg) v.cf v.π i (v.leg hS i) (letter (l, some a)))
  rw [Charts.physicalWindow, hp']
  exact FixedPorts.pack_transport j.X.toReg P c.w.m (B₀)
    (fun l j => (v.D l j).toReg) v.cf
    v.π i pp
    (FixedPorts.physical_ordered (c := c) (B₀) j.motion v.agree v.system v.warm
      v.D v.cf v.π t hS i hε) (eq₀) u H

end Charts
end Columns
end
end SectionConjecture.LogBound.PriceChange
