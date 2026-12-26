import SectionConjecture.LogBound.OperandSheets.Issued
import SectionConjecture.LogBound.PassiveWindows.MarkedSource

/-!
# Compile the source of the same placed instruction

Trmean 37–109 and Proof-TemplateProducts §6. Insert the complex
code in the supplied chart on its full array, before taking any
window. Keep the identification with the sampled operand.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels PassiveWindows
open PlacementMean OperandLetters
open scoped Classical

attribute [local instance] Arch.nonzero

variable {D : Design} {P d : ℕ} [NeZero P] {r : Regime} {k R : ℝ}
    {c : ProductDisks.Chart r k P d} {p : Factors c}
    {X S : ThermalReg c.F.W.thermalScale} (G : ScanReading.Product c.F.W X)
    (hR : 0 < R)
    (V : (D.I ⊕ D.J) × Option (Slot D.q × List Bool) →
      (beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X))
    (j : X ◇ S ⇝ ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post)
    (s : Cell c.F.W S) (T : Bool → X ⇝ X) (Q : X ⇝ X)
    (x : Cell c.F.W (beltP P c.w.m ◇ X)) (y : Cell c.F.W X)
    (full : transfer (width c) p.program.x.toCell = augment j s x)

/-- Before the choice of order or strike, put the gates of the
marked atoms in the actual arithmetic program. -/
def source :
    Terms (D.pair.term R false) (D.pair.term R true) p where
  X := X
  S := S
  j := j
  s := s
  A := GatedTrees.archCode (G := G) D.pair hR (D.copies idG V) (D.copies_o idG V)
  T := T
  Q := Q
  x := x
  y := y
  full := full

theorem source_code :
    (source (D := D) (p := p) G hR V j s T Q x y full).A =
      GatedTrees.archCode (G := G) D.pair hR (D.copies idG V) (D.copies_o idG V) := rfl

theorem source_input :
    (source (D := D) (p := p) G hR V j s T Q x y full).x = x := rfl

end
end SectionConjecture.LogBound.OperandSheets
